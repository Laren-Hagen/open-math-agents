import OMAStatements.S_mo_288937

open Filter Topology Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_288937.main := by
  rintro ⟨f,a,ha,hpos,hreg,hzero,hinf,h⟩
  let s : ℝ := 1/4
  obtain ⟨z,hL,hR⟩ := h (s : ℂ) (by norm_num [s]) (by norm_num [s])
  let g (x : ℝ) := f x * Real.exp (s * ∫ t in (1:ℝ)..x, f t ^ 2)
  have hcast (x : ℝ) : (f x : ℂ) * Complex.exp ((s : ℂ) * ((∫ t in (1:ℝ)..x, f t^2 : ℝ) : ℂ)) =
      (g x : ℂ) := by simp [g,Complex.ofReal_exp]
  have hL' := (Complex.continuous_re.tendsto z).comp hL
  have hR' := (Complex.continuous_re.tendsto (-z)).comp hR
  simp only [Function.comp_def,hcast,intervalIntegral.integral_ofReal,Complex.ofReal_re,Complex.neg_re] at hL' hR'
  have pos (x : ℝ) (hx : 0 < x) : 0 < g x := mul_pos (hpos x hx) (Real.exp_pos _)
  have hz : 0 ≤ z.re := by
    apply ge_of_tendsto hL'
    filter_upwards [self_mem_nhdsWithin, (nhdsWithin_le_nhds (s := Ioi 0)) (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with ε hε he
    exact intervalIntegral.integral_nonneg (le_of_lt he) (fun u hu => (pos u (lt_of_lt_of_le hε hu.1)).le)
  have cont (b : ℝ) (hb : 1 ≤ b) : ContinuousOn g (Icc 1 b) := by
    have hf : ContinuousOn f (Icc 1 b) := (hreg 1).continuousOn.mono (fun x hx => lt_of_lt_of_le zero_lt_one hx.1)
    have hi : IntegrableOn (fun t => f t ^ 2) (Icc 1 b) volume := (hf.pow 2).integrableOn_compact isCompact_Icc
    rw [← uIcc_of_le hb] at hi
    have hp := intervalIntegral.continuousOn_primitive_interval hi
    rw [uIcc_of_le hb] at hp
    exact hf.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hp))
  have hi : 0 < ∫ x in (1:ℝ)..2, g x := by
    apply intervalIntegral.integral_pos (by norm_num) (cont _ (by norm_num))
    · exact fun x hx => (pos x (zero_lt_one.trans hx.1)).le
    · exact ⟨1,by norm_num,pos 1 zero_lt_one⟩
  have hr : (∫ x in (1:ℝ)..2, g x) ≤ -z.re := by
    apply ge_of_tendsto hR'
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with b hb
    have hb' : 1 ≤ b := by linarith
    apply intervalIntegral.integral_mono_interval le_rfl (by norm_num) hb
    · exact (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ (fun x hx => (pos x (zero_lt_one.trans hx.1)).le))
    · apply ContinuousOn.intervalIntegrable
      simpa [uIcc_of_le hb'] using cont b hb'
  linarith
