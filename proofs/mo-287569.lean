import OMAStatements.S_mo_287569
import Mathlib

/-! For the exponential counterexample described in the statement, summing
the three geometric series gives a positive integrable function on (0,∞).
The integral of the original function is zero. -/

open scoped Topology
open Filter Set MeasureTheory Asymptotics Real

private noncomputable def eTerm (a x : ℝ) := exp (-a * x)
private noncomputable def exampleFun (x : ℝ) := eTerm 1 x - 3 * eTerm 2 x + 2 * eTerm 4 x
private noncomputable def seriesValue (x : ℝ) :=
  let r := exp (-x)
  r / (1 + r) - r^2 / (1 + r^2)

private lemma example_sum {x : ℝ} (hx : 0 < x) :
    (∑' n : ℕ, exampleFun (((n : ℝ) + 1)*x)) = seriesValue x := by
  let r := exp (-x)
  have hr : 0 < r := exp_pos _
  have h1 : r < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  have term (j : ℕ) (hj : 0 < j) :
      HasSum (fun n : ℕ => eTerm j (((n : ℝ) + 1)*x)) (r^j * (1-r^j)⁻¹) := by
    have h := (hasSum_geometric_of_lt_one (pow_nonneg hr.le j) (pow_lt_one₀ hr.le h1 (Nat.ne_of_gt hj))).mul_left (r^j)
    convert! h using 1
    ext n
    simp only [eTerm, r, ← exp_nat_mul, ← exp_add]
    congr 1
    ring
  have h := ((term 1 (by decide)).sub ((term 2 (by decide)).mul_left 3)).add ((term 4 (by decide)).mul_left 2)
  simp only [exampleFun]
  rw [show (∑' n : ℕ, (eTerm 1 (((n:ℝ)+1)*x) - 3 * eTerm 2 (((n:ℝ)+1)*x) + 2 * eTerm 4 (((n:ℝ)+1)*x))) =
    r*(1-r)⁻¹ - 3*(r^2*(1-r^2)⁻¹) + 2*(r^4*(1-r^4)⁻¹) by simpa using h.tsum_eq]
  change _ = r/(1+r) - r^2/(1+r^2)
  have h₂ := pow_lt_one₀ hr.le h1 (by decide : 2 ≠ 0)
  have h₄ := pow_lt_one₀ hr.le h1 (by decide : 4 ≠ 0)
  field_simp [ne_of_gt (sub_pos.mpr h1), ne_of_gt (sub_pos.mpr h₂), ne_of_gt (sub_pos.mpr h₄),
    show 1 + r ≠ 0 by positivity, show 1 + r^2 ≠ 0 by positivity]
  ring

private lemma series_bounds {x : ℝ} (hx : 0 < x) : 0 < seriesValue x ∧ seriesValue x ≤ exp (-x) := by
  let r := exp (-x)
  have hr : 0 < r := exp_pos _
  have h1 : r < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  change 0 < r/(1+r) - r^2/(1+r^2) ∧ r/(1+r) - r^2/(1+r^2) ≤ r
  constructor
  · rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hr (sub_pos.mpr h1)]
  · have h := div_le_self hr.le (show 1 ≤ 1+r by linarith)
    linarith [show 0 ≤ r^2/(1+r^2) by positivity]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_287569.main) := by
  intro h
  have rapid (m : ℕ) : exampleFun =O[atTop] (fun x : ℝ => x ^ (-(m:ℝ))) := by
    have hO (a : ℝ) (ha : 0 < a) := (isLittleO_exp_neg_mul_rpow_atTop ha (-(m:ℝ))).isBigO
    exact ((hO 1 (by norm_num)).sub ((hO 2 (by norm_num)).const_mul_left 3)).add ((hO 4 (by norm_num)).const_mul_left 2)
  have hz : exampleFun 0 = 0 := by norm_num [exampleFun, eTerm]
  have hd : DifferentiableAt ℝ exampleFun 0 := by unfold exampleFun eTerm; fun_prop
  have hsmall : exampleFun =O[𝓝[>] (0:ℝ)] (fun x : ℝ => x ^ (1:ℝ)) := by
    simpa [hz] using hd.isBigO_sub.mono (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  have hi (a : ℝ) (ha : 0 < a) : IntegrableOn (eTerm a) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0
  have hi₁ := hi 1 (by norm_num)
  have hi₂ := (hi 2 (by norm_num)).const_mul 3
  have hi₄ := (hi 4 (by norm_num)).const_mul 2
  have jint (a : ℝ) (ha : 0 < a) : (∫ x in Ioi 0, eTerm a x) = 1/a := by
    simpa [eTerm] using integral_exp_mul_Ioi (neg_lt_zero.mpr ha) 0
  have hzero : (∫ x in Ioi 0, exampleFun x) = 0 := by
    simp only [exampleFun]
    rw [integral_add (f := fun x => eTerm 1 x - 3 * eTerm 2 x) (hi₁.sub hi₂) hi₄, integral_sub hi₁ hi₂, integral_const_mul, integral_const_mul,
      jint 1 (by norm_num), jint 2 (by norm_num), jint 4 (by norm_num)]
    norm_num
  obtain ⟨hinter,hterms⟩ := h exampleFun rapid ⟨1, by norm_num, hsmall⟩ ((hi₁.sub hi₂).add hi₄) hzero
  have hs : IntegrableOn seriesValue (Ioi 0) := by
    have hcont : Continuous seriesValue := by
      change Continuous (fun x : ℝ => exp (-x) / (1 + exp (-x)) - exp (-x)^2 / (1 + exp (-x)^2))
      fun_prop (disch := intros; positivity)
    apply (integrableOn_exp_neg_Ioi 0).mono' hcont.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (0:ℝ)))] with x hx
    simpa [Real.norm_eq_abs, abs_of_pos (series_bounds hx).1] using (series_bounds hx).2
  have hpos : 0 < ∫ x in Ioi 0, seriesValue x := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae _ hs).mpr
    · rw [inter_eq_right.mpr (show Ioi 0 ⊆ Function.support seriesValue from fun x hx => (series_bounds hx).1.ne')]
      simp
    · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (0:ℝ)))] with x hx using (series_bounds hx).1.le
  have heq : (∫ x in Ioi 0, ∑' n : ℕ, exampleFun (((n:ℝ)+1)*x)) = ∫ x in Ioi 0, seriesValue x :=
    setIntegral_congr_fun measurableSet_Ioi fun _ hx => example_sum hx
  linarith
