import OMAStatements.S_mo_178994

open OMA.S_mo_178994 Set

private theorem inHull {n d} (X : Fin n → Point d) (i : Fin n) : X i ∈ hull X := by
  refine ⟨fun k => if k=i then 1 else 0, fun k => by by_cases h : k = i <;> simp [h], by simp, ?_⟩
  intro j
  simp [ite_mul]

private theorem weighted {n d} (X : Fin n → Point d) (w : Fin n → ℝ)
    (z u : Point d) (hw : ∀ j, ∑ i, w i * X i j = z j) :
    linear u z = ∑ i, w i * linear u (X i) := by
  unfold linear
  simp_rw [← hw, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem liftBound {n d} {X : Fin n → Point d} {u : Point d} {b : ℝ}
    (h : ∀ i, linear u (X i) ≤ b) : ∀ z ∈ hull X, linear u z ≤ b := by
  rintro z ⟨w,hw,hs,hz⟩
  rw [weighted X w z u hz]
  calc
    _ ≤ ∑ i, w i * b := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)
    _ = b := by rw [← Finset.sum_mul,hs,one_mul]

private theorem weightsAtFace {n d} {X : Fin n → Point d} {u : Point d} {b : ℝ}
    (h : ∀ i, linear u (X i) ≤ b) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (z : Point d) (hz : ∀ j, ∑ i, w i*X i j=z j) :
    linear u z = b ↔ ∀ i, w i ≠ 0 → linear u (X i) = b := by
  have diff : ∑ i, w i * (b-linear u (X i)) = b-linear u z := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hs,one_mul,← weighted X w z u hz]
  constructor
  · intro he i hi
    have h0 : ∑ j, w j*(b-linear u (X j))=0 := by rw [diff,he,sub_self]
    have each := (Finset.sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ Finset.univ) =>
      mul_nonneg (hw j) (sub_nonneg.mpr (h j)))).mp h0 i (Finset.mem_univ i)
    linarith [(mul_eq_zero.mp each).resolve_left hi]
  · intro he
    have zero : ∑ i, w i*(b-linear u (X i))=0 := Finset.sum_eq_zero fun i _ => by
      by_cases hi : w i = 0
      · simp [hi]
      · simp [he i hi]
    linarith [diff]

private def traceMap {n d} (X : Fin n → Point d) (F : ↥(faces X)) : ↥(patterns X) :=
  ⟨X ⁻¹' F.val, by
    obtain ⟨u,b,hu,hF⟩ := F.property
    refine ⟨u,b,fun i => hu _ (inHull X i),?_⟩
    intro i
    change X i ∈ F.val ↔ _
    rw [hF]
    exact and_iff_right (inHull X i)⟩

private theorem traceOrder {n d} (X : Fin n → Point d) (F G : ↥(faces X)) :
    traceMap X F ≤ traceMap X G ↔ F ≤ G := by
  constructor
  · intro h z hz
    obtain ⟨u,b,hu,hF⟩ := F.property
    obtain ⟨v,c,hv,hG⟩ := G.property
    rw [hF] at hz
    rw [hG]
    refine ⟨hz.1,?_⟩
    obtain ⟨w,hw,hs,hz'⟩ := hz.1
    apply (weightsAtFace (fun i => hv _ (inHull X i)) w hw hs z hz').2
    have hu' := (weightsAtFace (fun i => hu _ (inHull X i)) w hw hs z hz').1 hz.2
    intro i hi
    have hFi : X i ∈ F.val := by rw [hF]; exact ⟨inHull X i,hu' i hi⟩
    have hGi : X i ∈ G.val := h (show i ∈ (traceMap X F).val from hFi)
    rw [hG] at hGi
    exact hGi.2
  · intro h i hi
    exact h hi

private noncomputable def traceIso {n d} (X : Fin n → Point d) : ↥(faces X) ≃o ↥(patterns X) where
  toEquiv := Equiv.ofBijective (traceMap X) ⟨
    fun F G he => le_antisymm ((traceOrder X F G).mp he.le) ((traceOrder X G F).mp he.ge),
    by
      rintro ⟨T,u,b,hu,hT⟩
      let F := {z ∈ hull X | linear u z = b}
      refine ⟨⟨F,u,b,liftBound hu,rfl⟩,Subtype.ext ?_⟩
      ext i
      change (X i ∈ hull X ∧ linear u (X i) = b) ↔ i ∈ T
      simp only [inHull,true_and,hT]⟩
  map_rel_iff' := traceOrder X _ _

theorem OMA.solution : type_of% @OMA.S_mo_178994.main := by
  intro P inst n d
  constructor
  · rintro ⟨X,hinj,hvert,⟨iso⟩⟩
    refine ⟨X,?_,⟨iso.trans (traceIso X)⟩⟩
    intro i
    have h := (traceMap X ⟨{X i},hvert i⟩).property
    change X ⁻¹' {X i} ∈ patterns X at h
    have he : X ⁻¹' {X i} = {i} := by
      ext j
      change X j = X i ↔ j = i
      exact hinj.eq_iff
    rwa [he] at h
  · rintro ⟨X,hvert,⟨iso⟩⟩
    have inj : Function.Injective X := by
      intro i j hij
      obtain ⟨u,b,_,ht⟩ := hvert i
      have hi := (ht i).1 (Set.mem_singleton i)
      exact ((ht j).2 (hij ▸ hi)).symm
    refine ⟨X,inj,?_,⟨iso.trans (traceIso X).symm⟩⟩
    intro i
    obtain ⟨u,b,hu,ht⟩ := hvert i
    refine ⟨u,b,liftBound hu,?_⟩
    ext z
    constructor
    · rintro rfl
      exact ⟨inHull X i,(ht i).1 rfl⟩
    · rintro ⟨⟨w,hw,hs,hz⟩,he⟩
      have hidx (j : Fin n) (hw' : w j ≠ 0) : j = i :=
        (ht j).2 <| (weightsAtFace hu w hw hs z hz).1 he j hw'
      have hsingle (j : Fin n) (hj : j ≠ i) : w j = 0 :=
        by_contra fun h => hj (hidx j h)
      have wi : w i = 1 := by
        rw [Finset.sum_eq_single i (fun j _ hj => hsingle j hj)
          (by simp)] at hs
        exact hs
      change z = X i
      funext k
      rw [← hz k, Finset.sum_eq_single i,wi,one_mul]
      · intro j _ hj
        simp [hsingle j hj]
      · simp
