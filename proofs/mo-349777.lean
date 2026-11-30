import OMAStatements.S_mo_349777

open Set Filter Topology ComplexConjugate
open OMA.S_mo_349777

namespace DiagonalKernel
private abbrev E := Fin 1 → ℂ
private abbrev D := Metric.ball (0 : E) 1

private noncomputable def K (n : ℕ) (p : E × E) : ℂ :=
  ((4 / 5 : ℂ) * (1 - p.1 0 * conj (p.2 0))) ^ n

private theorem symmK (n : ℕ) (z w : E) : conj (K n (z,w)) = K n (w,z) := by
  norm_num [K, mul_comm, map_ofNat]

private theorem regularK (n : ℕ) : HermitianSesqui D (K n) := by
  have hol (w : E) : DifferentiableOn ℂ (fun z : E => K n (z,w)) D := by
    change DifferentiableOn ℂ (fun z : E => ((4/5 : ℂ) * (1 - z 0 * conj (w 0))) ^ n) D
    fun_prop
  refine ⟨fun w _ => hol w,fun z _ => ?_,fun z _ w _ => (symmK n z w).symm⟩
  simpa only [symmK] using hol z

private theorem bound (z : E) (hz : z ∈ D) : ‖(4/5 : ℂ) * (1 - z 0 * conj (z 0))‖ ≤ 4/5 := by
  have hn := (norm_le_pi_norm z 0).trans_lt (mem_ball_zero_iff.mp hz)
  have hs : 0 ≤ 1 - Complex.normSq (z 0) := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (z 0)]
  rw [norm_mul,Complex.mul_conj,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs]
  norm_num
  nlinarith [Complex.normSq_nonneg (z 0)]

private theorem diag (C : Set E) (hC : C ⊆ D) :
    TendstoUniformlyOn (fun n z => K n (z,z)) (fun _ => 0) atTop C := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 4/5 by norm_num) (by norm_num)
  filter_upwards [h.eventually_lt_const hε] with n hn z hz
  change dist (0 : ℂ) (_ ^ n) < ε
  rw [dist_zero_left,norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) (bound z (hC hz)) n).trans_lt hn

end DiagonalKernel
open DiagonalKernel in
theorem OMA.solution : type_of% @OMA.S_mo_349777.main := by
  intro h
  let z : E := fun _ => 1/2
  let w : E := fun _ => -(1/2)
  have hz : z ∈ D := by norm_num [z,mem_ball_zero_iff,norm_div]
  have hw : w ∈ D := by norm_num [w,mem_ball_zero_iff,norm_div]
  have hk : HermitianSesqui D (fun _ => 0) := by
    refine ⟨fun _ _ => differentiableOn_const _,fun _ _ => ?_,by simp⟩
    simp
  have hc := h 1 D Metric.isOpen_ball (Metric.isConnected_ball (by norm_num)) K (fun _ => 0)
    regularK hk (fun C _ => diag C) {(z,w)} isCompact_singleton (singleton_subset_iff.mpr ⟨hz,hw⟩)
  have hp := hc.tendsto_at (mem_singleton (z,w))
  have hone (n : ℕ) : K n (z,w) = 1 := by norm_num [K,z,w,map_ofNat]
  simp only [hone] at hp
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hp)
