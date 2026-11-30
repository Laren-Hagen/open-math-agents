import OMAStatements.S_oeis_a304239

namespace MertensFirstExtrema
open OMA.S_oeis_a304239

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem values : mertens 0 = 0 ∧ mertens 1 = 1 ∧ mertens 2 = 0 ∧
    mertens 31 = -4 ∧ mertens 39 = 0 ∧
    ∀ i : Fin 39, 2 < i.val → mertens i.val ≠ 0 ∧ |mertens i.val| ≤ 4 ∧
      (i.val < 31 → |mertens i.val| < 4) := by decide +kernel

private theorem first : isIndex 1 := by
  obtain ⟨v0,v1,v2,_⟩ := values
  refine ⟨0,2,by decide,by decide,v0,v2,?_,?_,?_⟩
  · intro k h h'
    have : k = 1 := by omega
    simp [this,v1]
  · intro k h h'
    have : k = 1 := by omega
    simp [this]
  · omega

private theorem second : isIndex 31 := by
  obtain ⟨_,_,v2,v31,v39,bounds⟩ := values
  refine ⟨2,39,by decide,by decide,v2,v39,?_,?_,?_⟩
  · intro k h h'
    exact (bounds ⟨k,h'⟩ h).1
  · intro k h h'
    simpa [v31] using (bounds ⟨k,h'⟩ h).2.1
  · intro k h h'
    simpa [v31] using (bounds ⟨k,by omega⟩ h).2.2 h'

private theorem earlier {k : ℕ} (hk : k < 31) (h : isIndex k) : k = 1 := by
  obtain ⟨_,_,v2,v31,_,bounds⟩ := values
  obtain ⟨a,b,ha,hb,hza,hzb,hne,hmax,_⟩ := h
  by_contra h1
  have two : 2 < k := by
    by_contra! hle
    have : k = 2 := by omega
    subst k
    exact hne 2 ha hb v2
  have a31 : a < 31 := by omega
  have b39 : 39 ≤ b := by
    by_contra! hsmall
    exact (bounds ⟨b,hsmall⟩ (show 2 < b by omega)).1 hzb
  have big := hmax 31 a31 (by omega)
  have small : |mertens k| < 4 := (bounds ⟨k,by omega⟩ two).2.2 hk
  rw [v31] at big
  norm_num at big
  omega

end MertensFirstExtrema
open MertensFirstExtrema OMA.S_oeis_a304239 in
theorem OMA.solution : type_of% @OMA.S_oeis_a304239.main := by
  classical
  have countEq (n : ℕ) (hn : n ≤ 31) :
      Nat.count isIndex n = ((Finset.range n).filter (· = 1)).card := by
    rw [Nat.count_eq_card_filter_range]
    congr 1
    apply Finset.filter_congr
    intro k hk
    exact ⟨earlier (lt_of_lt_of_le (Finset.mem_range.mp hk) hn), fun h => h ▸ first⟩
  have c1 : Nat.count isIndex 1 = 0 := by rw [countEq 1 (by decide)]; decide
  have c31 : Nat.count isIndex 31 = 1 := by rw [countEq 31 (by decide)]; decide
  exact ⟨c1 ▸ Nat.nth_count first, c31 ▸ Nat.nth_count second⟩
