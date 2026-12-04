import OMAStatements.S_mo_102080

/-!
The inverse-orbit embedding for a compact group action. Joint continuity gives
B -> C(G,H), Haar full support gives injectivity into L2, and left translations
of Haar measure implement the conjugated action by L2 isometries.
-/

open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace D7HaarEmbedding

variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [SecondCountableTopology G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {B : Set H} [MulAction G B] [ContinuousSMul G B]

noncomputable def orbit (x : B) : C(G,H) :=
  ⟨fun g => ((g⁻¹ • x : B) : H),
    continuous_subtype_val.comp (continuous_inv.smul continuous_const)⟩

lemma orbit_continuous : Continuous (orbit (G:=G) (B:=B)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_subtype_val.comp (continuous_snd.inv.smul continuous_fst)

noncomputable def embed (x : B) : Lp H 2 (Measure.haar : Measure G) :=
  ContinuousMap.toLp 2 Measure.haar ℝ (orbit x)

lemma embed_continuous : Continuous (embed (G:=G) (B:=B)) :=
  (ContinuousMap.toLp 2 Measure.haar ℝ).continuous.comp orbit_continuous

lemma embed_injective : Function.Injective (embed (G:=G) (B:=B)) := by
  intro x y h
  have hF : orbit (G:=G) x = orbit y := ContinuousMap.toLp_injective Measure.haar h
  have hv := congrArg (fun f : C(G,H) => f 1) hF
  apply Subtype.ext
  simpa only [orbit,ContinuousMap.coe_mk,inv_one,one_smul] using hv

lemma embed_affine
    (hAff : ∀ (g : G) (x y z : B) (a b : ℝ), 0 ≤ a → 0 ≤ b → a+b=1 →
      (z:H)=a•(x:H)+b•(y:H) →
      ((g•z:B):H)=a•((g•x:B):H)+b•((g•y:B):H))
    (x y z : B) (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1)
    (hz : (z:H)=a•(x:H)+b•(y:H)) :
    embed (G:=G) z = a•embed x+b•embed y := by
  have he : orbit (G:=G) z = a•orbit x+b•orbit y := by
    ext g
    exact hAff g⁻¹ x y z a b ha hb hab hz
  simp only [embed,he,map_add,map_smul]

lemma embed_comp (g : G) (x : B) :
    embed (G:=G) (g•x) = Lp.compMeasurePreserving (fun t : G => g⁻¹*t)
      (measurePreserving_mul_left Measure.haar g⁻¹) (embed (G:=G) x) := by
  let hp := measurePreserving_mul_left (Measure.haar : Measure G) g⁻¹
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜:=ℝ) (p:=2) Measure.haar (orbit (g•x)),
    Lp.coeFn_compMeasurePreserving (embed (G:=G) x) hp,
    hp.quasiMeasurePreserving.ae (ContinuousMap.coeFn_toLp (𝕜:=ℝ) (p:=2) Measure.haar (orbit x))]
    with t ht1 ht2 ht3
  change (embed (G:=G) (g•x) : G → H) t = orbit (g•x) t at ht1
  change (embed (G:=G) x : G → H) (g⁻¹*t) = orbit x (g⁻¹*t) at ht3
  rw [ht1,ht2,Function.comp_apply,ht3]
  simp only [orbit,ContinuousMap.coe_mk,mul_inv_rev,inv_inv,mul_smul]

lemma embed_isometric (g : G) (x y : B) :
    dist (embed (G:=G) (g•x)) (embed (G:=G) (g•y)) = dist (embed (G:=G) x) (embed (G:=G) y) := by
  rw [embed_comp,embed_comp]
  exact (Lp.isometry_compMeasurePreserving
    (measurePreserving_mul_left Measure.haar g⁻¹)).dist_eq _ _

lemma whole : type_of% @OMA.S_mo_102080.main := by
  intro G H _ _ _ _ _ _ _ _ _ _ _ B hB hc _ _ hAff
  exact ⟨embed,embed_continuous,embed_injective,embed_affine hAff,embed_isometric⟩

end D7HaarEmbedding

theorem OMA.solution : type_of% @OMA.S_mo_102080.main := D7HaarEmbedding.whole
