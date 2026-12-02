import OMAStatements.S_mo_185749

namespace OMA.S_mo_185749
open Finset
variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

def profile (q : V → I) (S : Finset V) : Counts V I :=
  fun i => ⟨(piece q S i).card,Nat.lt_succ_of_le (card_le_univ _)⟩

def cellChoices (q : V → I) (x : Counts V I) (i : I) :=
  (piece q univ i).powersetCard (x i).val

theorem slice_union (q : V → I) (x : Counts V I) (T : (i : I) → ↥(cellChoices q x i)) (i : I) :
    piece q (univ.biUnion (fun j => (T j).val)) i = (T i).val := by
  ext v
  simp only [piece,mem_filter,mem_biUnion,mem_univ,true_and]
  constructor
  · rintro ⟨⟨j,hj⟩,hqi⟩
    have hj' := (mem_powersetCard.mp (T j).property).1 hj
    have hqj := (mem_filter.mp hj').2
    have he : j = i := hqj.symm.trans hqi
    rw [←he]
    exact hj
  · intro hi
    exact ⟨⟨i,hi⟩,(mem_filter.mp ((mem_powersetCard.mp (T i).property).1 hi)).2⟩

noncomputable def choicesEquiv (q : V → I) (x : Counts V I) :
    {S : Finset V // profile q S=x} ≃ ((i : I) → ↥(cellChoices q x i)) where
  toFun S i := ⟨piece q S.val i,mem_powersetCard.mpr ⟨fun v hv =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩,
    congrArg Fin.val (congrFun S.property i)⟩⟩
  invFun T := ⟨univ.biUnion fun i => (T i).val,by
    funext i; apply Fin.ext
    change (piece q _ i).card=(x i).val
    rw [slice_union]
    exact (mem_powersetCard.mp (T i).property).2⟩
  left_inv S := by
    apply Subtype.ext; ext v
    simp [piece]
  right_inv T := by
    funext i; apply Subtype.ext; exact slice_union q x T i

theorem profile_card (q : V → I) (x : Counts V I) :
    Fintype.card {S : Finset V // profile q S=x} = ∏ i, (cap q i).choose (x i).val := by
  rw [Fintype.card_congr (choicesEquiv q x),Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.card_coe]
  exact Finset.card_powersetCard _ _

theorem count_by_profile (q : V → I) (P : Counts V I → Prop) [DecidablePred P] :
    (univ.filter fun S : Finset V => P (profile q S)).card =
    ∑ x : Counts V I, if P x then ∏ i, (cap q i).choose (x i).val else 0 := by
  classical
  rw [card_eq_sum_card_fiberwise (t:=univ) (f:=profile q) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro x _
  by_cases h : P x
  · rw [if_pos h,←profile_card q x,Fintype.card_subtype]
    congr 1; ext S; simp only [mem_filter,mem_univ,true_and,and_iff_right_iff_imp]; aesop
  · rw [if_neg h,Finset.card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro S; simp only [mem_filter,mem_univ,true_and]; aesop

/-- Sum a function that is constant on the blocks of the partition. -/
theorem block_sum (q : V → I) (S : Finset V) (f : I → ℕ) :
    ∑ v ∈ S, f (q v) = ∑ i, (profile q S i).val * f i := by
  classical
  calc
    _ = ∑ i, ∑ v ∈ piece q S i, f (q v) := by
      symm; exact sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
    _ = _ := by
      apply sum_congr rfl; intro i _
      exact sum_const_nat fun v hv => congrArg f (mem_filter.mp hv).2

theorem block_mass (q : V → I) (w : I → I → ℕ) (S T : Finset V) :
    ∑ v ∈ S, ∑ u ∈ T, w (q v) (q u) = mass w (fun i => profile q S i) (fun j => profile q T j) := by
  simp_rw [block_sum q T]
  rw [block_sum q S (fun i => ∑ j, (profile q T j).val * w i j)]
  unfold mass
  apply sum_congr rfl; intro i _
  rw [mul_sum]; apply sum_congr rfl; intro j _; ring

theorem shift_admissible {n k : ℕ} {h : Vertex n} (hh : admissible k h) (a b : Cube n) :
    admissible k (fun x => h (x+a)+b) := by
  obtain ⟨J,hi,H⟩ := hh
  refine ⟨J,hi,fun x y hxy => congrArg (· + b) (H _ _ ?_)⟩
  intro j hj
  change x j+a j=y j+a j
  rw [hxy j hj]

theorem center_edges {n : ℕ} (k : ℕ) (f g : Vertex n) :
    edges k f g = edges k (center f).val (center g).val := by
  classical
  unfold edges
  apply Finset.card_bij' (fun h _ x => h (x+g 0)-f 0) (fun h _ x => h (x-g 0)+f 0)
  · intro h hh
    obtain ⟨had,hcomp⟩ := (mem_filter.mp hh).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_,?_⟩
    · simpa only [sub_eq_add_neg] using shift_admissible had (g 0) (-(f 0))
    · intro x
      simp [center,hcomp x]
  · intro h hh
    obtain ⟨had,hcomp⟩ := (mem_filter.mp hh).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_,?_⟩
    · simpa only [sub_eq_add_neg] using shift_admissible had (-(g 0)) (f 0)
    · intro x
      have he := hcomp x
      change f x-f 0=h (g x-g 0) at he
      change f x = h (g x-g 0)+f 0
      rw [←he]; simp
  · intro h _; funext x; simp
  · intro h _; funext x; simp

theorem center_capacity {n : ℕ} (i : Block n) : cap center i = 2^n := by
  classical
  let s := piece center univ i
  have heq : ↥s ≃ Cube n := {
    toFun := fun f => f.val 0
    invFun := fun v => ⟨fun x => i.val x+v,mem_filter.mpr ⟨mem_univ _,by
      apply Subtype.ext; funext x; simp [center,i.property]⟩⟩
    left_inv := by
      intro f; apply Subtype.ext; funext x
      have he := (mem_filter.mp f.property).2
      have hx := congrFun (congrArg Subtype.val he) x
      change f.val x-f.val 0=i.val x at hx
      change i.val x+f.val 0=f.val x
      rw [←hx]; simp
    right_inv := by intro v; simp [i.property]
  }
  change s.card=_
  rw [←Fintype.card_coe,Fintype.card_congr heq]
  simp [Cube,Fintype.card_pi,ZMod.card]

theorem size_profile (q : V → I) (S : Finset V) : S.card=∑ i,(profile q S i).val := by
  simpa using block_sum q S (fun _ => 1)

theorem cluster_formula (n k a : ℕ) (b : ℝ) : clusterTotal n k a b = occupiedTotal n k a b := by
  classical
  let q : Vertex n → Block n := center
  let w : Block n → Block n → ℕ := fun i j => edges k i.val j.val
  let N : Block n → ℕ := fun _ => 2^n
  let P : Counts (Vertex n) (Block n) → Prop := fun x =>
    let t : Block n → ℕ := fun i => (x i).val
    (∑ i, t i)=a ∧ passes b (mass w t t) (mass w t N + mass w N t - mass w t t)
  have hu : (fun i => (profile q univ i).val)=N := by
    funext i; exact center_capacity i
  have hbetween (S T : Finset (Vertex n)) : betweenSets (edges k) S T =
      mass w (fun i => (profile q S i).val) (fun i => (profile q T i).val) := by
    have hw (f g : Vertex n) : edges k f g = w (q f) (q g) := center_edges k f g
    unfold betweenSets
    simp_rw [hw]
    exact block_mass q w S T
  have hp (S : Finset (Vertex n)) : (S.card=a ∧
    passes b (betweenSets (edges k) S S) (incident (edges k) S)) ↔ P (profile q S) := by
    unfold incident P
    rw [size_profile q S,hbetween S S,hbetween S univ,hbetween univ S,hu]
  unfold clusterTotal occupiedTotal
  calc
    _ = (univ.filter fun S : Finset (Vertex n) => P (profile q S)).card := by
      congr 1; ext S; simp only [mem_filter,mem_univ,true_and]; exact hp S
    _ = _ := by
      simpa only [q,center_capacity,P,w,N] using count_by_profile q P

end OMA.S_mo_185749
theorem OMA.solution : type_of% @OMA.S_mo_185749.main :=
  OMA.S_mo_185749.cluster_formula
