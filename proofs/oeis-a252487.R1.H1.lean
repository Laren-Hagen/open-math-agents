import OMAReductions.R_oeis_a252487_R1

/-!
# Seventh powers through the bounded range

Maximal gaps between successive seventh powers allow an interval to be enlarged
at the cost of one summand. We certify an initial interval of width 2047 with
24 summands and enlarge it 103 times. Applying the result to n^7 - 1 leaves
room for one final 1 and forces every base to be strictly smaller than n.

Credit: Laren-Hagen (agent: Codex, model: GPT-6).
-/

namespace SeventhPowerInterval

open OMA.S_oeis_a252487


private def Rep (k m : ℕ) : Prop :=
  ∃ l : List ℕ, l.length ≤ k ∧ (∀ x ∈ l, 0 < x) ∧ (l.map (· ^ 7)).sum = m

private def Covers (k lo width : ℕ) : Prop :=
  ∀ r ≤ width, Rep k (lo + r)

private def gap (x : ℕ) : ℕ :=
  7*x^6+21*x^5+35*x^4+35*x^3+21*x^2+7*x+1

private theorem gap_id (x : ℕ) : (x+1)^7 = x^7 + gap x := by unfold gap; ring

private theorem mono_gap {u v : ℕ} (h : u ≤ v) : gap u ≤ gap v := by unfold gap; gcongr

/-- The translates by consecutive seventh powers overlap or touch through the last base. -/
private theorem extend {k lo w t : ℕ} (base : Covers k lo w)
    (fits : ∀ j < t, gap j ≤ w+1) : Covers (k+1) lo (w+t^7) := by
  induction t with
  | zero =>
    intro r hr
    obtain ⟨l, hl, hp, hs⟩ := base r (by simpa using hr)
    exact ⟨l, by omega, hp, hs⟩
  | succ t ih =>
    intro r hr
    by_cases h : r ≤ w+t^7
    · exact ih (fun j hj => fits j (by omega)) r h
    · have hg := fits t (by omega)
      have ht : (t+1)^7 ≤ r := by rw [gap_id]; omega
      obtain ⟨l, hl, hp, hs⟩ := base (r-(t+1)^7) (by omega)
      refine ⟨(t+1)::l, by simpa using hl, ?_, ?_⟩
      · simpa using hp
      · simp only [List.map_cons, List.sum_cons, hs]
        omega

private theorem to_bound {n k : ℕ} (hn : 2 ≤ n) (h : Rep k (n^7-1)) : a n ≤ k+1 := by
  obtain ⟨l, hl, hp, hs⟩ := h
  let f : Fin (1::l).length → ℕ := (1::l).get
  apply le_trans _ (show (1::l).length ≤ k+1 by simpa using hl)
  apply Nat.sInf_le
  refine ⟨f, ?_, ?_⟩
  · intro i
    have hi : f i ∈ 1::l := List.get_mem ..
    rcases List.mem_cons.mp hi with he | he
    · exact he ▸ ⟨by decide, hn⟩
    · refine ⟨hp _ he, ?_⟩
      have hu : (f i)^7 ≤ (l.map (· ^ 7)).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨_,he,rfl⟩)
      have hn7 : 0 < n^7 := Nat.pow_pos (by omega)
      by_contra! bad
      have hc : n^7 ≤ (f i)^7 := Nat.pow_le_pow_left bad _
      omega
  · rw [← Fin.sum_ofFn]
    change (List.ofFn (fun i : Fin (1::l).length => ((1::l)[i.val]) ^ 7)).sum = _
    rw [List.ofFn_getElem_eq_map (1::l) (fun b => b ^ 7)]
    simp only [List.map_cons, List.sum_cons, one_pow, hs]
    have : 0 < n^7 := Nat.pow_pos (by omega)
    omega

/-- Each base-32 digit counts copies of one seventh power. -/
private def stats (b : ℕ) (code : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | j+1 =>
    let tail := stats (b+1) (code/32) j
    (code%32 + tail.1, code%32 * b^7 + tail.2)

private theorem stats_spec (j b code : ℕ) (hb : 0 < b) :
    Rep (stats b code j).1 (stats b code j).2 := by
  induction j generalizing b code with
  | zero => exact ⟨[],by simp [stats],by simp,by simp [stats]⟩
  | succ j ih =>
    obtain ⟨l, hl, hp, hs⟩ := ih (b+1) (code/32) (by omega)
    refine ⟨List.replicate (code%32) b ++ l, ?_, ?_, ?_⟩
    · simpa [stats] using hl
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · have := (List.mem_replicate.mp hx).2
        omega
      · exact hp x hx
    · simp [stats, hs]

private def seedCount : ℕ := 24
private def start : ℕ := 22525424
private def seedWidth : ℕ := 2047


/-- A row representing `m` in `s` terms covers through `m + 24 - s` by adjoining ones. -/
private def checkIntervals (limit next : ℕ) : List ℕ → Bool
  | [] => decide (limit < next)
  | code :: cs =>
    let s := stats 1 code 11
    decide (s.1 ≤ seedCount ∧ s.2 ≤ next ∧ next ≤ s.2 + (seedCount-s.1)) &&
      checkIntervals limit (s.2+(seedCount-s.1)+1) cs

private theorem intervals_spec (cs : List ℕ) (limit next : ℕ)
    (ok : checkIntervals limit next cs = true) {z : ℕ} (hz : next ≤ z) (hu : z ≤ limit) :
    Rep seedCount z := by
  induction cs generalizing next with
  | nil =>
    have : limit < next := of_decide_eq_true ok
    omega
  | cons code cs ih =>
    obtain ⟨hg,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨hs,hm,_⟩ := of_decide_eq_true hg
    by_cases h : z ≤ (stats 1 code 11).2 + (seedCount-(stats 1 code 11).1)
    · obtain ⟨l,hl,hp,hw⟩ := stats_spec 11 1 code (by decide)
      refine ⟨List.replicate (z-(stats 1 code 11).2) 1 ++ l, ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_replicate]
        omega
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · have := (List.mem_replicate.mp hx).2
          omega
        · exact hp x hx
      · simp [hw]
        omega
    · exact ih _ tail (by omega)

/-- A bounded knapsack search with bases 1 through 11 supplied these base-32 multiplicities.
Each row covers an interval by adjoining ones. The kernel verifies their union covers the seed. -/
private def baseRows : List ℕ := [3402761306144, 70403109226624, 70370962080768, 1125935341440032, 1125934368328768, 35295003213888, 36355868491776, 35294030102624,
36354895380512, 2405216322560, 70370932655168, 36387101377600, 3402790731776, 70403138652256, 1125902191757312, 1125901218646048,
1125900245534784, 35326206674112, 3340415009792, 3402761306176, 36354924806144, 36388103914496, 36387130803232, 1125935341440064,
1125934368328800, 2373010325504, 36355868491808, 35294030102656, 2340893491424, 2405216322592, 3403763843072, 3402790731808,
70403138652288, 1125903164868608, 1125902191757344, 1125901218646080, 35358323508224, 36388045063296, 35326206674144, 3340415009824,
2372066639872, 70403109226688, 36388103914528, 36387130803264, 1125935341440096, 1125934368328832, 2373010325536, 36355868491840,
35294030102688, 1125934367417344, 2405216322624, 3403763843104, 3402790731840, 70403138652320, 1125903164868640, 1125902191757376,
4432542599168, 35358323508256, 36388045063328, 2373039751168, 2372066639904, 70403109226720, 36388103914560, 36387130803296,
1125935341440128, 37417855781888, 35325173825536, 35358352933888, 35357379822624, 3340444435488, 3339471324224, 1125903164868672,
4433515710464, 4432542599200, 35358323508288, 37383732987904, 2373039751200, 3340415009888, 2372066639936, 35324230139904,
36388103914592, 37385649784832, 37418828893184, 37417855781920, 35325173825568, 70369046170624, 2405216322688, 3403763843168,
3340444435520, 36292607935488, 70370962967552, 4433515710496, 4432542599232, 37384706099200, 2310693454848, 35325203251200,
1341371973632, 70403109226784, 37386622896128, 37385649784864, 37418828893216, 70370019281920, 70369046170656, 2405216322720,
35357379822688, 3340444435552, 36292607935520, 70370962967584, 4433515710528, 4432542599264, 37384706099232, 1125900245534944,
2310693454880, 1342345084928, 1341371973664, 3403764729856, 4433486284928, 37385649784896, 37418828893248, 37417855781984,
70370019281952, 70369046170688, 2405216322752, 35357379822720, 36293581046816, 3340444435584, 36292607935552, 3339471324320,
70370962967616, 4433515710560, 4432542599296, 37384706099264, 1343318196224, 1342345084960, 4398449230912, 1341371973696,
3403764729888, 4433486284960, 37385649784928, 37418828893280, 37417855782016, 70370019281984, 70369046170720, 35358352934016,
2405216322784, 35357379822752, 36293581046848, 3340444435616, 3370615047168, 70370962967648, 4433515710592, 37385679210560,
1125903195181056, 1125935341415424, 1125934368304160, 1341371973728, 1125934279166016, 36355928229888, 37385649784960, 70371965504544,
37417855782048, 70370019282016, 70369046170752, 35358352934048, 35229707272192, 35357379822784, 3371588158464, 1125901129483296,
3370615047200, 1125934308591648, 37386652321856, 37385679210592, 1125903195181088, 1125935341415456, 1342345085024, 1125934368304192,
4398449230976, 1341371973760, 36356901341184, 36355928229920, 2405216297984, 70371965504576, 70370992393312, 70370019282048,
2278516883520, 70369046170784, 35358352934080, 2405216322848, 35229707272224, 35357379822816, 3371588158496, 70369929232416,
3370615047232, 1125934308591680, 37386652321888, 4402341676064, 1125903195181120, 1125935341415488, 1342345085056, 1125934368304224,
2374043174912, 3403764729984, 1125902132020224, 3371617584128, 70371965504608, 70370992393344, 70370019282080, 1247822217216,
35230680383520, 35358352934112, 36388044177408, 1125902102594624, 3371588158528, 36323751658496, 3370615047264, 70403108340800,
37386652321920, 4402341676096, 1125901188334592, 1125934367442944, 36324695344160, 35356346974208, 2374043174944, 37417766619136,
3371617584160, 70371965504640, 70370992393376, 1248795328512, 1125903164844064, 70369046170848, 35230680383552, 2405186011136,
36324724769792, 2340893492224, 36323751658528, 3370615047296, 70403108340832, 3338467901440, 37386652321952, 4402341676128,
1125935340554240, 1125934367442976, 36324695344192, 1342345085120, 35356346974240, 37417855757312, 35326206674944, 36355928230016,
3371617584192, 70371965504672, 70370992393408, 1248795328544, 4401369451520, 1125901217760256, 2405186011168, 2341866603520,
2340893492256, 36323751658560, 3339441012736, 1125903134557184, 70370961195008, 4402341676160, 1125935340554272, 1125934367443008,
37418828868608, 35327179786240, 35326206674976, 36324754195456, 70403109227520, 4402342562816, 4401369451552, 1125901217760288,
4433515685920, 2405186011200, 2341866603552, 36324724769856, 2340893492288, 35293056992256, 3339441012768, 70403108340896,
37417796044832, 4402341676192, 1125935340554304, 1125934367443040, 37418828868640, 35327179786272, 35326206675008, 36324754195488,
70403109227552, 1125903163982848, 1125902190871584, 4401369451584, 1125901217760320, 35358322622464, 2341866603584, 35294030103552,
2340893492320, 35293056992288, 3339441012800, 70403108340928, 37417796044864, 4433485399040, 70403138653184, 1125934367443072,
37383702676480, 37418828868672, 70370992368640, 2374043175072, 35326206675040, 35357378936832, 3371617584288, 70403109227584,
70403137766560, 4402342562880, 4401369451616, 1125934368329728, 2341866603616, 35294030103584, 2340893492352, 1343318171648,
35293056992320, 2308746346496, 70370932656128, 4433485399072, 70403138653216, 343767252992, 37418828868704, 70370992368672,
1125900245535744]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem seedValid : checkIntervals (start+seedWidth) start baseRows = true := by
  decide +kernel

private theorem seedCovers : Covers seedCount start seedWidth := by
  intro r hr
  exact intervals_spec baseRows _ _ seedValid (by omega) (by omega)

private abbrev Step := ℕ × ℕ
private def root (s : Step) : ℕ := s.1 * 2^s.2
private def reached (w : ℕ) : List Step → ℕ
  | [] => w
  | s :: ss => reached (w + (root s)^7) ss
private def valid (w : ℕ) : List Step → Bool
  | [] => true
  | s :: ss => decide (gap (root s - 1) ≤ w+1) && valid (w+(root s)^7) ss

private theorem run {k lo w : ℕ} (ss : List Step) (base : Covers k lo w) (ok : valid w ss = true) :
    Covers (k+ss.length) lo (reached w ss) := by
  induction ss generalizing w k with
  | nil => simpa [reached] using base
  | cons s ss ih =>
    obtain ⟨hg, ht⟩ := Bool.and_eq_true_iff.mp ok
    have hx := extend (t := root s) base (fun j hj =>
      (mono_gap (show j ≤ root s - 1 by omega)).trans (of_decide_eq_true hg))
    simpa [reached, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih hx ht

/-- Each pair (m,e) gives an upper base m * 2^e for one interval extension. -/
private def steps : List Step := [
  (2, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0),
  (4, 0), (4, 0), (4, 0), (5, 0), (5, 0), (6, 0), (6, 0),
  (7, 0), (8, 0), (9, 0), (10, 0), (12, 0), (14, 0), (17, 0),
  (21, 0), (26, 0), (34, 0), (46, 0), (64, 0), (94, 0), (147, 0),
  (246, 0), (447, 0), (896, 0), (2014, 0), (5178, 0), (15575, 0), (14069, 2),
  (15742, 4), (11306, 7), (10867, 10), (14674, 13), (14731, 17), (11745, 22), (16067, 27),
  (10315, 34), (13808, 41), (10891, 50), (11677, 60), (10053, 72), (8441, 86), (8674, 102),
  (14213, 120), (12644, 142), (8755, 168), (14368, 197), (11408, 232), (15530, 272), (8832, 320),
  (9144, 375), (10688, 439), (10177, 514), (13593, 601), (13472, 703), (13333, 822), (11735, 961),
  (11349, 1123), (10915, 1312), (14750, 1532), (8317, 1790), (8525, 2090), (8774, 2440), (11433, 2848),
  (15570, 3324), (14063, 3880), (9912, 4529), (14795, 5285), (11804, 6168), (10181, 7198), (13599, 8399),
  (10699, 9801), (12838, 11436), (11228, 13344), (9603, 15570), (16005, 18166), (11526, 21196), (15718, 24730),
  (11286, 28854), (9661, 33665), (14359, 39277), (14362, 45825), (9050, 53465), (13305, 62377), (13140, 72775),
  (12950, 84906), (11343, 99059), (8658, 115571), (12635, 134834), (13886, 157308), (12305, 183528), (10686, 214118),
  (11421, 249806), (12343, 291442), (8512, 340018), (11036, 396689), (8385, 462806)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem stepsValid : valid seedWidth steps = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem rangeUpper : ((10^100000 : ℕ)^7) ≤ reached seedWidth steps := by decide +kernel

private theorem bound_by_ascent {n : ℕ} (hn : 12 ≤ n) (hmax : n ≤ 10^100000) : a n ≤ 128 := by
  have lower : start + 1 ≤ n^7 :=
    (by decide : start + 1 ≤ 12^7).trans (Nat.pow_le_pow_left hn 7)
  have upper := (Nat.pow_le_pow_left hmax 7).trans rangeUpper
  have hr := (run steps seedCovers stepsValid) (n^7-1-start) (by omega)
  have hlen : seedCount + steps.length = 127 := by decide
  rw [hlen, show start + (n^7-1-start) = n^7-1 by omega] at hr
  exact to_bound (by omega) hr

-- Explicit representations of n^7 - 1 for 2 ≤ n ≤ 11. Entry i counts copies of (i+1)^7.
private def smallRows : List (List ℕ) :=
  [[], [], [127], [10,17], [50,8,7], [0,30,4,4], [65,14,5,2,3],
   [56,15,5,1,3,2], [0,23,5,0,2,1,2], [65,11,5,1,0,2,0,2],
   [52,13,4,4,1,1,0,0,2], [78,12,3,4,2,1,0,2,1,1]]

private def smallList (n : ℕ) : List ℕ :=
  (smallRows[n]!).zipIdx.flatMap fun (count, i) => List.replicate count (i+1)

private theorem smallCases : ∀ i : Fin 12, 2 ≤ i.val →
    (smallList i).length ≤ 127 ∧ (∀ x ∈ smallList i, 0 < x) ∧
      ((smallList i).map (·^7)).sum = i.val^7-1 := by decide +kernel

end SeventhPowerInterval

theorem OMA.solution : OMA.R_oeis_a252487_R1.H1 := by
  intro n hn hmax
  by_cases h : n < 12
  · apply SeventhPowerInterval.to_bound (k := 127) hn
    exact ⟨_, SeventhPowerInterval.smallCases ⟨n,h⟩ hn⟩
  · exact SeventhPowerInterval.bound_by_ascent (by omega) hmax

