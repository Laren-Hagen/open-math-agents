import OMAStatements.S_mo_176121

open Set MeasureTheory
open OMA.S_mo_176121
namespace EntropyEnvelope
variable {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
private abbrev S (α : Type*) [Fintype α] := stdSimplex ℝ α
private noncomputable def H (p : S α) : ℝ := ent p.val
private noncomputable abbrev L (α : Type*) [Fintype α] := Real.log (Fintype.card α)
omit [Nonempty α] in
private theorem hc : Continuous (H : S α → ℝ) := by
  exact continuous_finsetSum _ (fun i _ => Real.continuous_negMulLog.comp ((continuous_apply i).comp continuous_subtype_val))
omit [Nonempty α] in
private theorem oc (W : α → S β) : Continuous (hOut W) := by
  exact continuous_finsetSum _ (fun i _ => Real.continuous_negMulLog.comp (continuous_finsetSum _ (fun x _ => ((continuous_apply x).comp continuous_subtype_val).mul continuous_const)))
private theorem hb : H (stdSimplex.barycenter : S α) = L α := by
  have hn : (Fintype.card α : ℝ) ≠ 0 := by positivity
  simp [H,ent,Real.negMulLog,Real.log_inv,L,hn]
private theorem entropy_bounds (p : S α) : H p ∈ Icc 0 (L α) := by
  constructor
  · exact Finset.sum_nonneg (fun i _ => Real.negMulLog_nonneg (p.property.1 i) (stdSimplex.le_one p i))
  · let N : ℝ := Fintype.card α
    have hN : 0 < N := by dsimp [N]; positivity
    have h := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ)
      (w := fun _ : α => N⁻¹) (p := p.val) (fun _ _ => inv_nonneg.mpr hN.le)
      (by simp [N,hN.ne']) (fun i _ => p.property.1 i)
    simp only [smul_eq_mul,← Finset.mul_sum,p.property.2,mul_one] at h
    change H p ≤ Real.log N
    change N⁻¹ * H p ≤ Real.negMulLog N⁻¹ at h
    rw [Real.negMulLog,Real.log_inv] at h
    have := mul_le_mul_of_nonneg_left h hN.le
    field_simp [hN.ne'] at this
    linarith

private noncomputable def point {X : Type*} [MeasurableSpace X] (x : X) : ProbabilityMeasure X :=
  ⟨Measure.dirac x,inferInstance⟩

private theorem integrable_continuous {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {μ : Measure X} [IsFiniteMeasure μ] {u : X → ℝ} (hu : Continuous u) :
    Integrable u μ :=
  hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem boundedOut (W : α → S β) (c : ℝ) :
    BddBelow (hOut W '' {p | c ≤ ent p.val}) := by
  exact (isCompact_range (oc W)).bddBelow.mono (image_subset_range ..)

private theorem boundsG (W : α → S β) (c : ℝ) : BddBelow ((fun μ : ProbabilityMeasure (S α) => ∫ p : S α, hOut W p ∂(μ : Measure (S α))) ''
      {μ : ProbabilityMeasure (S α) | c ≤ ∫ p : S α, H p ∂(μ : Measure (S α))}) := by
    obtain ⟨m,hm⟩ := (isCompact_range (oc W)).bddBelow
    refine ⟨m,?_⟩
    rintro y ⟨μ,_,rfl⟩
    simpa using integral_mono (μ := (μ : Measure (S α))) (integrable_const m)
      (integrable_continuous (oc W)) (fun p => hm (mem_range_self p))

private theorem envelope_le_input_minimum (W : α → S β) (c : ℝ) (hc' : c ≤ L α) : g W c ≤ f W c := by
  unfold f
  refine le_csInf (s := hOut W '' {p | c ≤ ent p.val}) ?_ ?_
  · exact ⟨_,⟨stdSimplex.barycenter,hc'.trans_eq hb.symm,rfl⟩⟩
  rintro _ ⟨p,hp,rfl⟩
  apply csInf_le (boundsG W c)
  refine ⟨point p,?_,?_⟩
  · change c ≤ ∫ x, H x ∂(Measure.dirac p)
    simpa [H] using hp
  · change (∫ x, hOut W x ∂(Measure.dirac p)) = _
    simp

/-- The feasible set of laws is compact and contains the point mass at the uniform input. -/
private theorem exists_minimizing_law (W : α → S β) (c : ℝ) (hc' : c ≤ L α) :
    ∃ μ : ProbabilityMeasure (S α), c ≤ ∫ p : S α, H p ∂(μ : Measure (S α)) ∧ g W c = ∫ p : S α, hOut W p ∂(μ : Measure (S α)) := by
  let t := {μ : ProbabilityMeasure (S α) | c ≤ ∫ p : S α, H p ∂(μ : Measure (S α))}
  have hH := ProbabilityMeasure.continuous_integral_continuousMap (⟨H,hc⟩ : C(S α,ℝ))
  have hO := ProbabilityMeasure.continuous_integral_continuousMap (⟨hOut W,oc W⟩ : C(S α,ℝ))
  have ht : IsCompact t := (isClosed_le continuous_const hH).isCompact
  have hn : t.Nonempty := ⟨point stdSimplex.barycenter,by
    change c ≤ ∫ p : S α, H p ∂(Measure.dirac stdSimplex.barycenter)
    simpa [hb] using hc'⟩
  obtain ⟨μ,hμ,hm⟩ := ht.exists_isMinOn hn hO.continuousOn
  refine ⟨μ,hμ,IsLeast.csInf_eq ⟨⟨μ,hμ,rfl⟩,?_⟩⟩
  rintro _ ⟨ν,hν,rfl⟩
  exact hm hν


private noncomputable def mix (μ ν : ProbabilityMeasure (S α)) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b = 1) : ProbabilityMeasure (S α) :=
  ⟨ENNReal.ofReal a • μ.toMeasure + ENNReal.ofReal b • ν.toMeasure,⟨by
    simp [Measure.add_apply,← ENNReal.ofReal_add ha hb,hs]⟩⟩

omit [Nonempty α] in
private theorem mix_integral (μ ν : ProbabilityMeasure (S α)) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b = 1) (v : S α → ℝ) (hv : Continuous v) :
    ∫ p, v p ∂((mix μ ν a b ha hb hs).toMeasure) =
      a * (∫ p, v p ∂μ.toMeasure) + b * (∫ p, v p ∂ν.toMeasure) := by
  change (∫ p, v p ∂(ENNReal.ofReal a • μ.toMeasure + ENNReal.ofReal b • ν.toMeasure)) = _
  rw [integral_add_measure ((integrable_continuous hv).smul_measure ENNReal.ofReal_ne_top) ((integrable_continuous hv).smul_measure ENNReal.ofReal_ne_top)]
  simp [integral_smul_measure,ha,hb]

private theorem convex_entropy_envelope (W : α → S β) : ConvexOn ℝ (Icc 0 (L α)) (g W) := by
  refine ⟨convex_Icc ..,?_⟩
  intro x hx y hy a b ha hb hs
  obtain ⟨μ,hμ,eμ⟩ := exists_minimizing_law W x hx.2
  obtain ⟨ν,hν,eν⟩ := exists_minimizing_law W y hy.2
  rw [eμ,eν]
  simp only [smul_eq_mul]
  let τ := mix μ ν a b ha hb hs
  have hτ : a * x + b * y ≤ ∫ p : S α, H p ∂τ.toMeasure := by
    rw [mix_integral μ ν a b ha hb hs H hc]
    exact add_le_add (mul_le_mul_of_nonneg_left hμ ha) (mul_le_mul_of_nonneg_left hν hb)
  apply (csInf_le (boundsG W _) ⟨τ,hτ,rfl⟩).trans_eq
  exact mix_integral μ ν a b ha hb hs _ (oc W)

/-- A supporting line at an interior point, using the right derivative as its slope. -/
private theorem support {l c : ℝ} {h : ℝ → ℝ} (hh : ConvexOn ℝ (Icc 0 l) h)
    (hc : c ∈ Ioo 0 l) :
    ∃ d : ℝ, ∀ t ∈ Icc 0 l, h c + d * (t-c) ≤ h t := by
  have hm : c ∈ interior (Icc 0 l) := by rwa [interior_Icc]
  refine ⟨derivWithin h (Ioi c) c,?_⟩
  intro t ht
  rcases lt_trichotomy c t with hct | rfl | htc
  · have hd := hh.rightDeriv_le_slope_of_mem_interior hm ht hct
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr hct)] at hd
    linarith
  · simp
  · have hd := (hh.slope_le_leftDeriv_of_mem_interior ht hm htc).trans (hh.leftDeriv_le_rightDeriv_of_mem_interior hm)
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr htc)] at hd
    linarith

private theorem greatest (W : α → S β) (h : ℝ → ℝ) (hh : ConvexOn ℝ (Icc 0 (L α)) h)
    (hf : ∀ c ∈ Icc 0 (L α), h c ≤ f W c) {c : ℝ} (hc' : c ∈ Icc 0 (L α)) :
    h c ≤ g W c := by
  obtain ⟨μ,hμ,eq⟩ := exists_minimizing_law W c hc'.2
  rw [eq]
  have pointwise (t : ℝ) (ht : t ∈ Icc 0 (L α)) (p : S α) (hp : t ≤ H p) : h t ≤ hOut W p :=
    (hf t ht).trans (csInf_le (boundedOut W t) ⟨p,hp,rfl⟩)
  have h0 (p : S α) := pointwise 0 ⟨le_rfl,hc'.1.trans hc'.2⟩ p (entropy_bounds p).1
  have via (v : ℝ) (hv : ∀ᵐ p ∂μ.toMeasure, v ≤ hOut W p) : v ≤ ∫ p, hOut W p ∂μ.toMeasure := by
    simpa using integral_mono_ae (integrable_const v) (integrable_continuous (oc W)) hv
  rcases hc'.1.eq_or_lt with e | hpos
  · exact via _ (Filter.Eventually.of_forall (e ▸ h0))
  rcases hc'.2.eq_or_lt with e | hlt
  · have le : H ≤ᵐ[μ.toMeasure] (fun _ => L α) := Filter.Eventually.of_forall (fun p => (entropy_bounds p).2)
    have eqH := (integral_eq_iff_of_ae_le (integrable_continuous hc) (integrable_const _) le).mp
      (le_antisymm (integral_mono_ae (integrable_continuous hc) (integrable_const _) le) (by simpa [← e] using hμ))
    apply via
    filter_upwards [eqH] with p hp
    exact pointwise c hc' p (by change H p = L α at hp; linarith)
  obtain ⟨d,hd⟩ := support hh ⟨hpos,hlt⟩
  -- With a nonpositive slope the value at zero suffices. Otherwise integrate the supporting line.
  by_cases hn : d ≤ 0
  · exact via _ (Filter.Eventually.of_forall (fun p => (by nlinarith [hd 0 ⟨le_rfl,hc'.1.trans hc'.2⟩,mul_nonpos_of_nonpos_of_nonneg hn hpos.le] : h c ≤ h 0).trans (h0 p)))
  · have hi : Integrable (fun p : S α => d * (H p - c)) μ.toMeasure :=
      ((integrable_continuous hc).sub (integrable_const c)).const_mul d
    have hi' := integral_mono (μ := μ.toMeasure) ((integrable_const (h c)).add hi) (integrable_continuous (oc W))
      (fun p => (hd (H p) (entropy_bounds p)).trans (pointwise _ (entropy_bounds p) p le_rfl))
    simp only [Pi.add_apply,integral_add (integrable_const _) hi,integral_const,probReal_univ,
      one_smul,integral_const_mul,integral_sub (integrable_continuous hc) (integrable_const _)] at hi'
    linarith [mul_nonneg (le_of_not_ge hn) (sub_nonneg.mpr hμ)]

end EntropyEnvelope

open EntropyEnvelope in
theorem OMA.solution : type_of% @OMA.S_mo_176121.main := by
  intro α β _ _ _ W
  exact ⟨convex_entropy_envelope W,fun c hc => envelope_le_input_minimum W c hc.2,fun h hh hf _ ht => greatest W h hh hf ht⟩
