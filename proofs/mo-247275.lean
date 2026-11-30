import OMAStatements.S_mo_247275
import Mathlib

/-! The cumulative weights control integration against each Fourier character.
Rotations act diagonally on these characters, and the weighted averages are contractions. -/

open MeasureTheory Filter Set
open scoped Topology Interval
namespace OMA.RotationProof
open OMA.S_mo_247275
noncomputable section
/-- Test the cumulative-weight hypothesis against a continuously differentiable function. -/
private theorem cdf_test (z : ℕ → ℝ) (hz : ∀ k, z k ∈ Icc 0 1)
    (a : ℕ → ℕ → ℝ) (ha : ∀ n k, 0 ≤ a n k) (hs : ∀ n, HasSum (a n) 1)
    (hc : ∀ x ∈ Ioo (0 : ℝ) 1, Tendsto (fun n => ∑' k, if z k ≤ x then a n k else 0) atTop (𝓝 x))
    (f d : ℝ → ℂ) (hd : Continuous d) (hf : ∀ x, HasDerivAt f (d x) x) :
    Tendsto (fun n => ∑' k, a n k • f (z k)) atTop (𝓝 (∫ x in (0:ℝ)..1, f x)) := by
  classical
  let w (n k : ℕ) (x : ℝ) : ℝ := if z k ≤ x then a n k else 0
  let F (n : ℕ) (x : ℝ) := ∑' k, w n k x
  have wpos n k x : 0 ≤ w n k x := by dsimp [w]; split <;> simp [ha]
  have wle n k x : w n k x ≤ a n k := by dsimp [w]; split <;> simp [ha]
  have ws n x : Summable (fun k => w n k x) :=
    (hs n).summable.of_nonneg_of_le (fun k => wpos n k x) (fun k => wle n k x)
  have wm n k : Measurable (w n k) := measurable_const.ite measurableSet_Ici measurable_const
  have Fpos n x : 0 ≤ F n x := tsum_nonneg (fun k => wpos n k x)
  have Fle n x : F n x ≤ 1 := (Summable.tsum_le_tsum (fun k => wle n k x) (ws n x) (hs n).summable).trans_eq (hs n).tsum_eq
  -- Integrate the weighted indicators to express the error in terms of the cumulative weights.
  have hn n : HasSum (fun k => ∫ x in (0:ℝ)..1, w n k x • d x) (∫ x in (0:ℝ)..1, F n x • d x) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun k x => a n k * ‖d x‖)
    · exact fun k => ((wm n k).smul hd.measurable).aestronglyMeasurable
    · exact fun k => .of_forall fun x _ => by rw [norm_smul, Real.norm_of_nonneg (wpos ..)]; gcongr; apply wle
    · exact .of_forall fun x _ => (hs n).summable.mul_right _
    · simpa only [tsum_mul_right, (hs n).tsum_eq, one_mul] using hd.norm.intervalIntegrable (μ := volume) 0 1
    · exact .of_forall fun x _ => (ws n x).hasSum.smul_const _
  have ht : Tendsto (fun n => ∫ x in (0:ℝ)..1, F n x • d x) atTop (𝓝 (∫ x in (0:ℝ)..1, x • d x)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun x => ‖d x‖)
    · exact .of_forall fun n => ((Measurable.tsum (fun k => wm n k)).smul hd.measurable).aestronglyMeasurable
    · exact .of_forall fun n => .of_forall fun x _ => by rw [norm_smul, Real.norm_of_nonneg (Fpos ..)]; exact mul_le_of_le_one_left (norm_nonneg _) (Fle ..)
    · exact hd.norm.intervalIntegrable 0 1
    · filter_upwards [(volume : Measure ℝ).ae_ne 1] with x hx
      intro h
      rw [uIoc_of_le zero_le_one] at h
      exact (hc x ⟨h.1, lt_of_le_of_ne h.2 hx⟩).smul tendsto_const_nhds
  have hint n k : (∫ x in (0:ℝ)..1, w n k x • d x) = a n k • (f 1 - f (z k)) := by
    have he : (∫ x in (0:ℝ)..1, w n k x • d x) =
        ∫ x in (0:ℝ)..1, (Ioi (z k)).indicator (fun x => a n k • d x) x := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [(volume : Measure ℝ).ae_ne (z k)] with x hx
      intro _
      by_cases h : z k < x
      · simp [w, h.le, h]
      · simp [w, h, show ¬ z k ≤ x by grind]
    rw [he, intervalIntegral.integral_of_le zero_le_one, integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, inter_comm, Ioc_inter_Ioi, sup_eq_right.mpr (hz k).1,
      ← intervalIntegral.integral_of_le (hz k).2, intervalIntegral.integral_smul]
    congr 1
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x) (hd.intervalIntegrable _ _)
  have hex n : (∑' k, a n k • f (z k)) = f 1 - ∫ x in (0:ℝ)..1, F n x • d x := by
    have hi := hn n
    simp_rw [hint, smul_sub] at hi
    have h := ((hs n).smul_const (f 1)).sub hi
    simpa only [sub_sub_cancel, one_smul] using h.tsum_eq
  have contf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (f := fun x : ℝ => (x : ℂ) * f x)
    (f' := fun x : ℝ => 1 * f x + (x : ℂ) * d x)
    (fun x _ => (by simpa [Pi.mul_def] using! ((hasDerivAt_id x).ofReal_comp.mul (hf x))))
    ((by fun_prop : Continuous (fun x : ℝ => 1 * f x + (x : ℂ) * d x)).intervalIntegrable _ _)
  have hh : f 1 - (∫ x in (0:ℝ)..1, x • d x) = ∫ x in (0:ℝ)..1, f x := by
    simp only [one_mul, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, sub_zero] at hftc
    rw [intervalIntegral.integral_add (contf.intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun x : ℝ => (x : ℂ) * d x)).intervalIntegrable _ _)] at hftc
    simp_rw [Complex.real_smul]
    linear_combination -hftc
  simp_rw [hex]
  simpa only [hh] using (show Tendsto (fun n => f 1 - ∫ x in (0:ℝ)..1, F n x • d x) atTop
    (𝓝 (f 1 - ∫ x in (0:ℝ)..1, x • d x)) from tendsto_const_nhds.sub ht)

private abbrev H := Lp ℂ 2 circleHaar
private abbrev mode (m : ℤ) : H := fourierLp (T := (1 : ℝ)) 2 m
private abbrev P : H →L[ℂ] H := (innerSL ℂ (mode 0)).smulRight (mode 0)
private lemma P_apply (f : H) : P f = (∫ x, f x ∂circleHaar) • mode 0 := by
  change (inner ℂ (mode 0) f) • mode 0 = _
  congr 1
  have h := fourierBasis_repr (T := (1:ℝ)) f 0
  simpa [HilbertBasis.repr_apply_apply, fourierCoeff, fourier_zero, -fourier_apply] using h

private def rot (γ : ℝ) (k : ℕ) : H →ₗᵢ[ℂ] H :=
  Lp.compMeasurePreservingₗᵢ ℂ (rotPow γ k) (measurePreserving_add_right circleHaar _)

private theorem rot_mode (γ : ℝ) (k : ℕ) (m : ℤ) :
    rot γ k (mode m) = fourier m (((k:ℝ)*γ : ℝ) : UnitAddCircle) • mode m := by
  let t : UnitAddCircle := ((k:ℝ)*γ : ℝ)
  have hm : MeasurePreserving (rotPow γ k) circleHaar circleHaar := measurePreserving_add_right _ _
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (mode m) hm, hm.quasiMeasurePreserving.ae_eq_comp (coeFn_fourierLp 2 m),
    Lp.coeFn_smul (fourier m t) (mode m), coeFn_fourierLp (T := (1:ℝ)) 2 m] with x h₁ h₂ h₃ h₄
  change (Lp.compMeasurePreserving (rotPow γ k) hm (mode m)) x = (fourier m t • mode m) x
  rw [h₁, h₂, h₃]
  change fourier m (x + t) = fourier m t * (mode m x)
  rw [h₄]
  simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul, mul_comm]

/-- Uniform contractions extend convergence on the Fourier modes to their closed span. -/
private theorem extend_modes (A : ℕ → H →L[ℂ] H) (hA : ∀ n, ‖A n‖ ≤ 1)
    (hm : ∀ m, Tendsto (fun n => A n (mode m)) atTop (𝓝 (P (mode m)))) (f : H) :
    Tendsto (fun n => A n f) atTop (𝓝 (P f)) := by
  let S := Submodule.span ℂ (Set.range mode)
  have hd : f ∈ closure (S : Set H) := by
    change f ∈ S.topologicalClosure
    rw [show S.topologicalClosure = ⊤ from span_fourierLp_closure_eq_top (by simp)]
    trivial
  have hgood (g : H) (hg : g ∈ S) : Tendsto (fun n => A n g) atTop (𝓝 (P g)) := by
    induction hg using Submodule.span_induction with
    | mem y hy => obtain ⟨m,rfl⟩ := hy; exact hm m
    | zero => simp
    | add x y hx hy h1 h2 => simpa only [map_add] using h1.add h2
    | smul c x hx h => simpa only [map_smul] using h.const_smul c
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hp⟩ := Metric.continuousAt_iff.mp (P.continuous.continuousAt (x := f)) (ε / 3) (by positivity)
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hd (min δ (ε / 3)) (lt_min hδ (by positivity))
  have hgf := (dist_comm f g).symm ▸ hfg
  have hpg := hp (lt_of_lt_of_le hgf (min_le_left ..))
  filter_upwards [Metric.tendsto_nhds.mp (hgood g hg) (ε / 3) (by positivity)] with n hn
  have hdist : dist (A n f) (A n g) ≤ dist f g := by
    simp only [dist_eq_norm, ← map_sub]
    exact ((A n).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hA n))
  have hfg' := lt_of_lt_of_le hfg (min_le_right ..)
  linarith [dist_triangle (A n f) (A n g) (P f), dist_triangle (A n g) (P g) (P f)]

end
end OMA.RotationProof

open OMA.RotationProof in
theorem OMA.solution : type_of% @OMA.S_mo_247275.main := by
  intro γ _ a ha hs hc f
  let B (n k : ℕ) : H →L[ℂ] H := (a n k : ℂ) • (rot γ k).toContinuousLinearMap
  have hb n k : ‖B n k‖ ≤ a n k := by
    dsimp only [B]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (ha n k)]
    exact mul_le_of_le_one_right (ha n k) (rot γ k).norm_toContinuousLinearMap_le
  have sb n : Summable (B n) := (hs n).summable.of_norm_bounded (hb n)
  let A (n : ℕ) := ∑' k, B n k
  have he n (g : H) : A n g = OMA.S_mo_247275.weightedAvg γ a n g := by
    exact ((ContinuousLinearMap.apply ℂ H g).map_tsum (sb n))
  have hnorm n : ‖A n‖ ≤ 1 := by
    have sn := (hs n).summable.of_nonneg_of_le (fun k => norm_nonneg (B n k)) (hb n)
    exact (norm_tsum_le_tsum_norm sn).trans ((sn.tsum_le_tsum (hb n) (hs n).summable).trans_eq (hs n).tsum_eq)
  have hm (m : ℤ) : Tendsto (fun n => A n (mode m)) atTop (𝓝 (P (mode m))) := by
    let χ (x : ℝ) := fourier m (x : UnitAddCircle)
    have hcχ : Continuous χ := (fourier m).continuous.comp (AddCircle.continuous_mk' (1 : ℝ))
    let q := ∫ x in (0:ℝ)..1, χ x
    have hscalar := cdf_test (fun k : ℕ => Int.fract ((k:ℝ)*γ))
      (fun k => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩) a ha hs hc χ _
      (continuous_const.mul hcχ) (hasDerivAt_fourier 1 m)
    have hseq : Tendsto (fun n => ∑' k : ℕ, a n k • χ ((k:ℝ)*γ)) atTop (𝓝 q) := by
      simpa only [χ, AddCircle.coe_fract, q] using hscalar
    have hcalc n : A n (mode m) = (∑' k : ℕ, a n k • χ ((k:ℝ)*γ)) • mode m := by
      rw [he]
      unfold OMA.S_mo_247275.weightedAvg
      change (∑' k, (a n k : ℂ) • (rot γ k (mode m))) = _
      simp_rw [rot_mode, smul_smul]
      change (∑' k : ℕ, ((a n k : ℂ) * χ ((k:ℝ)*γ)) • mode m) = _
      simp_rw [Complex.real_smul]
      apply Summable.tsum_smul_const
      apply (hs n).summable.of_norm_bounded
      intro k
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha n k),
        show ‖χ ((k:ℝ)*γ)‖ = 1 from Circle.norm_coe _, mul_one]
    have hq : q = ∫ x, fourier m x ∂OMA.S_mo_247275.circleHaar := by
      rw [AddCircle.integral_haarAddCircle]
      simpa [q, χ] using UnitAddCircle.intervalIntegral_preimage 0 (fourier m)
    have hmean : (∫ x, (mode m) x ∂OMA.S_mo_247275.circleHaar) = q :=
      (integral_congr_ae (coeFn_fourierLp 2 m)).trans hq.symm
    have hp : q • mode m = P (mode m) := by
      rw [P_apply, hmean]
      by_cases h : m = 0
      · simp [h]
      · have hz := congrFun (fourierCoeff_fourier (T := (1 : ℝ)) m) 0
        have hq0 : q = 0 := by simpa [hq, fourierCoeff, fourier_zero, -fourier_apply, Pi.single_eq_of_ne (Ne.symm h)] using hz
        simp [hq0]
    simp_rw [hcalc]
    simpa only [hp] using (show Tendsto (fun n => (∑' k : ℕ, a n k • χ ((k:ℝ)*γ)) • mode m) atTop
      (𝓝 (q • mode m)) from hseq.smul tendsto_const_nhds)
  simpa only [he, P_apply] using extend_modes A hnorm hm f
