import OMAStatements.S_mo_75442
import Mathlib

/-! The two sections obtained by evaluating a polynomial at 0 and 2 over ℤ/4 are distinct. Every residue-field point kills the nilpotent element 2, so all their restrictions agree. -/

open AlgebraicGeometry CategoryTheory Opposite
open OMA.S_mo_75442

private abbrev R := ZMod 4
private noncomputable abbrev sourceScheme := Spec (CommRingCat.of R)
private noncomputable abbrev targetScheme := Spec (CommRingCat.of (Polynomial R))
private noncomputable def sectionAt (r : R) : sourceScheme ⟶ targetScheme :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom r))

private lemma sections_agree {L : CommRingCat.{0}} [IsReduced L]
    (f : Spec L ⟶ sourceScheme) : f ≫ sectionAt 0 = f ≫ sectionAt 2 := by
  let φ := Spec.preimage f
  have hnil : IsNilpotent ((2 : R)) := ⟨2, by decide⟩
  have hzero : φ.hom (2 : R) = 0 := (hnil.map φ.hom).eq_zero
  have hcomp : (CommRingCat.ofHom (Polynomial.evalRingHom (0:R))) ≫ φ =
      (CommRingCat.ofHom (Polynomial.evalRingHom (2:R))) ≫ φ := by
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro a
      simp
    · simpa using hzero.symm
  change f ≫ Spec.map _ = f ≫ Spec.map _
  rw [← Spec.map_preimage f, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg Spec.map hcomp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_75442.main) := by
  intro h
  have hle : nisnevichPrecoverage ≤ Scheme.etalePrecoverage := fun _ _ hS => hS.1
  have : nisnevichTopology.Subcanonical := GrothendieckTopology.Subcanonical.of_le
    ((Precoverage.toGrothendieck_mono hle).trans Scheme.etaleTopology_le_proetaleTopology)
  have inj := h (yoneda.obj targetScheme)
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _) sourceScheme
  have heq : sectionAt 0 = sectionAt 2 := by
    apply inj
    funext x
    exact sections_agree (sourceScheme.fromSpecResidueField x)
  have er := Spec.map_injective heq
  have ev := congrArg (fun g : CommRingCat.of (Polynomial R) ⟶ CommRingCat.of R => g.hom Polynomial.X) er
  have bad : (0:R) = 2 := by simpa using ev
  exact (by decide : (0:R) ≠ 2) bad
