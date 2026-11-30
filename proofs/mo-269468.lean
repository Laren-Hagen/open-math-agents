import OMAStatements.S_mo_269468
import Mathlib

/-! Use the identity scheme over the Laurent-series base. Its pullback is again terminal in the slice category, hence isomorphic to the original object for every proposed automorphism. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_269468.main := by
  intro p _ h
  let B := Spec (CommRingCat.of (LaurentSeries (ZMod p)))
  let X : Over B := Over.mk (𝟙 B)
  have hX : IsTerminal X := Over.mkIdTerminal
  obtain ⟨n, _, hn⟩ := h X
  obtain ⟨a, _, ha⟩ := hn 0
  let F := Over.pullback (Spec.map (CommRingCat.ofHom a.toRingHom))
  have hbase : IsTerminal (F.obj X) := hX.isTerminalObj F X
  exact ha ⟨hbase.uniqueUpToIso hX⟩
