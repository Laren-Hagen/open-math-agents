import OMAStatements.S_mo_235276
import Mathlib

/-! Translation differences kill periodic functions and act injectively on functions of bounded support. This separates the periodic span from the ordinary compactly supported integrable functions. Extend the ordinary integral linearly by zero on a complement containing the periodic span. -/

open MeasureTheory Set
open OMA.S_mo_235276

namespace OMA.GeneralizedIntegral
variable {d : ℕ}
private abbrev V (d : ℕ) := Coordinates d
private abbrev F (d : ℕ) := V d → ℝ
private abbrev Step (d : ℕ) := {v : V d // v ≠ 0}

private def diff (v : V d) : F d →ₗ[ℝ] F d where
  toFun f x := f (x+v) - f x
  map_add' f g := by ext x; simp [Pi.add_apply]; ring
  map_smul' c f := by ext x; simp [Pi.smul_apply, mul_sub]

private lemma diff_comm (u v : V d) (f : F d) : diff u (diff v f) = diff v (diff u f) := by
  ext x
  change (f (x+u+v)-f (x+u)) - (f (x+v)-f x) = _
  simp only [diff, LinearMap.coe_mk, AddHom.coe_mk]
  rw [show x+u+v = x+v+u by abel]
  ring

private def diffs : List (Step d) → (F d →ₗ[ℝ] F d)
  | [] => LinearMap.id
  | v :: l => (diff v.val).comp (diffs l)

private lemma diffs_comm_single (l : List (Step d)) (u : V d) (f : F d) :
    diffs l (diff u f) = diff u (diffs l f) := by
  induction l with
  | nil => rfl
  | cons v l ih => change diff _ (diffs l (diff u f)) = diff u (diff _ _); rw [ih, diff_comm]

private lemma diffs_comm (k l : List (Step d)) (f : F d) :
    diffs k (diffs l f) = diffs l (diffs k f) := by
  induction k with
  | nil => rfl
  | cons u k ih =>
    change diff _ (diffs k (diffs l f)) = diffs l (diff _ _)
    rw [ih, diffs_comm_single]

private lemma diffs_append (k l : List (Step d)) (f : F d) :
    diffs (k++l) f = diffs k (diffs l f) := by
  induction k with
  | nil => rfl
  | cons v k ih => exact congrArg (diff v.val) ih

private def boundedSupport (f : F d) := ∃ R : ℝ, ∀ x, f x ≠ 0 → ‖x‖ ≤ R

private lemma bounded_diff {f : F d} (hf : boundedSupport f) (v : V d) :
    boundedSupport (diff v f) := by
  obtain ⟨R,hR⟩ := hf
  refine ⟨R+‖v‖, fun x hx => ?_⟩
  by_cases h : f x = 0
  · have ht : f (x+v) ≠ 0 := by intro hh; exact hx (by simp [diff,hh,h])
    have H := norm_sub_le (x+v) v
    rw [add_sub_cancel_right] at H
    linarith [hR _ ht]
  · linarith [hR x h, norm_nonneg v]

private lemma bounded_diffs (l : List (Step d)) {f : F d} (hf : boundedSupport f) :
    boundedSupport (diffs l f) := by
  induction l with
  | nil => exact hf
  | cons v l ih => exact bounded_diff ih v.val

private lemma diff_injective_zero (v : Step d) {f : F d} (hf : boundedSupport f)
    (h : diff v.val f = 0) : f = 0 := by
  have hp : Function.Periodic f v.val := fun x => sub_eq_zero.mp (congrFun h x)
  obtain ⟨R,hR⟩ := hf
  ext x
  change f x = 0
  by_contra hx
  have hv : 0 < ‖v.val‖ := norm_pos_iff.mpr v.property
  obtain ⟨n,hn⟩ := exists_nat_gt ((R+‖x‖)/‖v.val‖)
  have hbig := (div_lt_iff₀ hv).mp hn
  have hnz : f (x+n • v.val) ≠ 0 := by rwa [hp.nsmul n x]
  have ht := norm_sub_le (x+n • v.val) x
  rw [add_sub_cancel_left, ← Nat.cast_smul_eq_nsmul ℝ n v.val, norm_smul,
    Real.norm_natCast] at ht
  simp only [Nat.cast_smul_eq_nsmul] at ht
  linarith [hR _ hnz]

private lemma diffs_injective_zero (l : List (Step d)) {f : F d} (hf : boundedSupport f)
    (h : diffs l f = 0) : f = 0 := by
  induction l with
  | nil => exact h
  | cons v l ih => exact ih (diff_injective_zero v (bounded_diffs l hf) h)

private def ordinary (d : ℕ) : Submodule ℝ (F d) where
  carrier := {f | HasCompactSupport f ∧ Integrable f volume}
  zero_mem' := ⟨HasCompactSupport.zero, integrable_zero _ _ _⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' c _ hf := ⟨hf.1.smul_left, hf.2.smul c⟩

private lemma annihilated {f : F d} (hd : 0 < d)
    (h : f ∈ Submodule.span ℝ {g : F d | PeriodicMeanZero g}) :
    ∃ l : List (Step d), diffs l f = 0 := by
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨b,hb,_⟩ := hf
    let i : Fin d := ⟨0,hd⟩
    refine ⟨[⟨b i,b.ne_zero i⟩], ?_⟩
    ext x
    exact sub_eq_zero.mpr (hb i x)
  | zero => exact ⟨[],rfl⟩
  | add f g _ _ hf hg =>
    obtain ⟨k,hk⟩ := hf
    obtain ⟨l,hl⟩ := hg
    exact ⟨k++l, by rw [map_add, diffs_append, diffs_comm k l f, hk, map_zero, diffs_append, hl, map_zero, add_zero]⟩
  | smul c f _ hf =>
    obtain ⟨l,hl⟩ := hf
    exact ⟨l, by rw [map_smul, hl, smul_zero]⟩

end OMA.GeneralizedIntegral

open OMA.GeneralizedIntegral in
theorem OMA.solution : type_of% @OMA.S_mo_235276.main := by
  intro d hd
  let P := Submodule.span ℝ {g : F d | PeriodicMeanZero g}
  have hdis : Disjoint P (ordinary d) := by
    apply Submodule.disjoint_def.mpr
    intro f hp hc
    obtain ⟨l,hl⟩ := annihilated hd hp
    have hcompact : HasCompactSupport f := hc.1
    obtain ⟨R,hR⟩ := hcompact.isBounded.exists_norm_le
    exact diffs_injective_zero l ⟨R, fun x hx => hR x (subset_closure hx)⟩ hl
  obtain ⟨Q,hPQ,hQ⟩ := hdis.exists_isCompl
  let I : ordinary d →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ x, f.val x
      map_add' := fun f g => integral_add f.property.2 g.property.2
      map_smul' := fun c f => integral_smul c f.val }
  let L := LinearMap.ofIsCompl hQ.symm I (0 : Q →ₗ[ℝ] ℝ)
  refine ⟨⊤, L.comp (⊤ : Submodule ℝ (F d)).subtype, ?_, ?_⟩
  · intro f hf hi
    refine ⟨Submodule.mem_top, ?_⟩
    exact LinearMap.ofIsCompl_apply_left hQ.symm (φ := I) (ψ := 0) ⟨f, hf, hi⟩
  · intro f hf
    refine ⟨Submodule.mem_top, ?_⟩
    exact LinearMap.ofIsCompl_apply_right hQ.symm (φ := I) (ψ := 0) ⟨f, hPQ (Submodule.subset_span hf)⟩
