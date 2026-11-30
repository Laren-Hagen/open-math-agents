import OMAStatements.S_mo_339849
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic

-- Laren-Hagen (Codex, GPT-6)
open OMA.S_mo_339849 MeasureTheory

open Filter Set Topology
private abbrev F := C(UnitInterval, ℝ)
private noncomputable def kernel : C(UnitInterval × UnitInterval, ℝ) := ContinuousMap.const _ (1 / 2)
private noncomputable def integrand (f : F) (s : ℝ) : ℝ :=
  (1 / 2) * f (Set.projIcc 0 1 zero_le_one s)

private theorem integrand_cont (f : F) : Continuous (integrand f) :=
  continuous_const.mul (f.continuous.comp continuous_projIcc)

/-- Differentiate the two primitives on the closed interval, including its endpoints. -/
private theorem inj : Function.Injective (volterraOp kernel) := by
  intro f g he
  ext t
  have primitive (u : F) : HasDerivWithinAt (fun b : ℝ => ∫ s in (0:ℝ)..b, integrand u s)
      (integrand u t) (Set.Icc 0 1) t :=
    (intervalIntegral.integral_hasDerivAt_right ((integrand_cont u).intervalIntegrable _ _)
      (integrand_cont u).stronglyMeasurable.stronglyMeasurableAtFilter
      (integrand_cont u).continuousAt).hasDerivWithinAt
  have same : Set.EqOn (fun b : ℝ => ∫ s in (0:ℝ)..b, integrand f s)
      (fun b : ℝ => ∫ s in (0:ℝ)..b, integrand g s) (Set.Icc 0 1) :=
    fun b hb => DFunLike.congr_fun he (⟨b,hb⟩ : UnitInterval)
  have e := (primitive g).congr same (same t.property)
  have ud := uniqueDiffOn_Icc (zero_lt_one : (0:ℝ) < 1) _ t.property
  have eq := ((primitive f).derivWithin ud).symm.trans (e.derivWithin ud)
  simp [integrand] at eq
  linarith

private theorem contracts (f : F) : ‖volterraOp kernel f‖ ≤ (1/2 : ℝ) * ‖f‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  change ‖∫ s in (0:ℝ)..t.val, integrand f s‖ ≤ _
  have hb : ∀ x ∈ Set.uIoc (0:ℝ) t.val, ‖integrand f x‖ ≤ (1/2:ℝ) * ‖f‖ := by
    intro x _
    simp only [integrand, norm_mul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (by norm_num)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [sub_zero, abs_of_nonneg t.property.1] at h
  exact h.trans (by nlinarith [t.property.2, norm_nonneg f, mul_nonneg (norm_nonneg f) (sub_nonneg.mpr t.property.2)])

/-- A polynomial decay bound suffices to separate every bounded annulus from an iterate. -/
private theorem iter_bound (m : ℕ) (f : F) :
    ((m:ℝ) + 1) * ‖(volterraOp kernel)^[m] f‖ ≤ ‖f‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    push_cast
    have h := contracts ((volterraOp kernel)^[m] f)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m)
      (sub_nonneg.mpr h), mul_nonneg (Nat.cast_nonneg (α := ℝ) m)
      (norm_nonneg ((volterraOp kernel)^[m] f))]

theorem OMA.solution : type_of% @OMA.S_mo_339849.main := by
  let _ : MeasurableSpace F := borel F
  let _ : BorelSpace F := ⟨rfl⟩
  intro μ hμ hzero
  let _ : IsFiniteMeasure μ := hμ
  refine ⟨kernel, inj, ?_⟩
  intro ε hε
  let B (n : ℕ) : Set F := {f | 1 ≤ (n:ℝ) * ‖f‖ ∧ ‖f‖ ≤ n}
  have meas (n : ℕ) : MeasurableSet (B n) :=
    (measurableSet_le measurable_const (measurable_const.mul continuous_norm.measurable)).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have mono : Monotone B := by
    intro a b hab f hf
    exact ⟨hf.1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) (norm_nonneg f)),
      hf.2.trans (by exact_mod_cast hab)⟩
  have inter : (⋂ n : ℕ, (B n)ᶜ) = {0} := by
    ext f
    simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · intro hall
      by_contra hf
      have hp : 0 < ‖f‖ := norm_pos_iff.mpr hf
      obtain ⟨n, hn⟩ := exists_nat_gt (max ‖f‖ (1 / ‖f‖))
      exact hall n ⟨(div_le_iff₀ hp).mp ((le_max_right _ _).trans hn.le),
        (le_max_left _ _).trans hn.le⟩
    · rintro rfl n
      simp [B]
  have limit := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (meas n).compl.nullMeasurableSet) (fun i j hij => compl_subset_compl.mpr (mono hij))
    ⟨0, measure_ne_top μ _⟩
  rw [inter, hzero] at limit
  obtain ⟨n, hn⟩ := (limit.eventually_lt_const (ENNReal.ofReal_pos.mpr hε)).exists
  refine ⟨B n, meas n, ⟨n*n+1, by omega, Set.disjoint_left.mpr ?_⟩, hn⟩
  rintro _ hg ⟨f, hf, rfl⟩
  have lo := hg.1
  have hi := hf.2
  have hi' := iter_bound (n*n+1) f
  push_cast at hi'
  have positive : 0 < ‖(volterraOp kernel)^[n*n+1] f‖ := by
    by_contra! hz
    have he := le_antisymm hz (norm_nonneg _)
    rw [he, mul_zero] at lo
    norm_num at lo
  nlinarith [mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α := ℝ) n)]
