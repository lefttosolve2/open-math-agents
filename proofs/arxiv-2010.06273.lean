import OMAStatements.S_arxiv_2010_06273

/-
A counterexample to the universal polytope claim, with consecutive patterns
of size201 and an infinitely based sum-closed permutation class.

The construction encodes three-letter balanced words in regular-gadget
inflated paths. Degree22 exposes a face; its decoded moments contain
(t,t²), 1/3<=t<=2/3, and obey y>=x². Infinitely many exposed projected
points contradict a finite convex hull. All proof code for this argument
is owner-authored. The exact target definitions are mirrored below.

Source context: Jacopo Borga and Raul Penaguiao, The feasible regions for
consecutive patterns of pattern-avoiding permutations, Discrete Mathematics
346(2)(2023),113219, DOI10.1016/j.disc.2022.113219 (refereed),
https://arxiv.org/abs/2010.06273 .
Canonical statement: @romechenko, statement PR#106704.
No outside proof of this target is used.
-/







/- Own exact mirrors and pattern-standardization ingredients for arxiv-2010.06273.
The target's private definitions are mirrored only for later definitional glue.
No actual root proof yet. -/
namespace PatternCore
abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

def SameRel {k n : ℕ} (pattern : Perm k) (host : Perm n)
    (positions : Fin k → Fin n) : Prop :=
  ∀ i j, pattern i < pattern j ↔ host (positions i) < host (positions j)

def IsPattern {k n : ℕ} (pattern : Perm k) (host : Perm n) : Prop :=
  ∃ positions : Fin k ↪o Fin n, SameRel pattern host positions

set_option maxHeartbeats 1000000 in
lemma sameRel_refl {n : ℕ} (p : Perm n) : SameRel p p id := fun _ _ => Iff.rfl
set_option maxHeartbeats 1000000 in
lemma isPattern_refl {n : ℕ} (p : Perm n) : IsPattern p p :=
  ⟨OrderEmbedding.ofStrictMono id strictMono_id,sameRel_refl p⟩

set_option maxHeartbeats 1000000 in
lemma sameRel_trans {k m n : ℕ} {p : Perm k} {q : Perm m} {r : Perm n}
    {e : Fin k → Fin m} {f : Fin m → Fin n}
    (h : SameRel p q e) (h' : SameRel q r f) : SameRel p r (f ∘ e) :=
  fun i j => (h i j).trans (h' (e i) (e j))

set_option maxHeartbeats 1000000 in
lemma isPattern_trans {k m n : ℕ} {p : Perm k} {q : Perm m} {r : Perm n}
    (h : IsPattern p q) (h' : IsPattern q r) : IsPattern p r := by
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := h'
  refine ⟨e.trans f,?_⟩
  intro i j
  exact (he i j).trans (hf (e i) (e j))

noncomputable def standardize {k n : ℕ} (host : Perm n) (e : Fin k ↪o Fin n) : Perm k := by
  classical
  let f := host ∘ e
  have hf : Function.Injective f := host.injective.comp e.injective
  let iso := Equiv.ofInjective f hf
  letI : Fintype (Set.range f) := Fintype.ofFinite _
  have hc : Fintype.card (Set.range f) = k := by
    rw [← Fintype.card_congr iso]
    exact Fintype.card_fin k
  exact iso.trans (Fintype.orderIsoFinOfCardEq (Set.range f) hc).symm.toEquiv

set_option maxHeartbeats 1000000 in
lemma standardize_sameRel {k n : ℕ} (host : Perm n) (e : Fin k ↪o Fin n) :
    SameRel (standardize host e) host e := by
  classical
  intro i j
  unfold standardize
  simp only [Equiv.trans_apply,OrderIso.coe_toEquiv,OrderIso.lt_iff_lt]
  rfl

set_option maxHeartbeats 1000000 in
lemma isPattern_standardize {k n : ℕ} (host : Perm n) (e : Fin k ↪o Fin n) :
    IsPattern (standardize host e) host := ⟨e,standardize_sameRel host e⟩

set_option maxHeartbeats 1000000 in
lemma sameRel_unique {k n : ℕ} (host : Perm n) (e : Fin k → Fin n)
    {p q : Perm k} (hp : SameRel p host e) (hq : SameRel q host e) : p = q := by
  let f : Fin k ≃o Fin k :=
    { toEquiv := p.symm.trans q
      map_rel_iff' := by
        intro i j
        change q (p.symm i) ≤ q (p.symm j) ↔ i ≤ j
        have hh := (hq (p.symm j) (p.symm i)).trans (hp (p.symm j) (p.symm i)).symm
        simpa only [Equiv.apply_symm_apply,not_lt] using not_congr hh }
  have he : f = OrderIso.refl _ := Subsingleton.elim _ _
  apply Equiv.ext
  intro i
  have hi := congrArg (fun g : Fin k ≃o Fin k => g (p i)) he
  simpa [f] using hi.symm

end PatternCore


/- Own prospective ingredients for arxiv-2010.06273. Not a root proof.
The whole construction and its unproved obligations are in PROOF_SKETCH.md.
No reduction or auxiliary step is submitted. -/
namespace PatternPath

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

def InvAdj {n : ℕ} (p : Perm n) (i j : Fin n) : Prop :=
  (i < j ∧ p j < p i) ∨ (j < i ∧ p i < p j)

instance {n : ℕ} (p : Perm n) : DecidableRel (InvAdj p) :=
  fun _ _ => inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))

def neighbors {n : ℕ} (p : Perm n) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (InvAdj p i)

def letterFn (c : Fin 3) : Fin 10 → Fin 10 :=
  ![![2,3,0,1,6,5,4,9,8,7], ![2,1,0,5,6,3,4,9,8,7],
    ![2,1,0,5,4,3,8,9,6,7]] c

set_option maxHeartbeats 1000000 in
lemma letterFn_involutive : ∀ c, Function.Involutive (letterFn c) := by
  change ∀ (c : Fin 3) (x : Fin 10), letterFn c (letterFn c x) = x
  decide

def letter (c : Fin 3) : Perm 10 where
  toFun := letterFn c
  invFun := letterFn c
  left_inv := letterFn_involutive c
  right_inv := letterFn_involutive c

set_option maxHeartbeats 1000000 in
lemma letter_regular : ∀ c : Fin 3, ∀ i : Fin 10,
    (neighbors (letter c) i).card = 2 := by decide

set_option maxHeartbeats 1000000 in
lemma letter_injective : Function.Injective letter := by
  change ∀ a b : Fin 3, letter a = letter b → a = b
  decide

def firstFn (r : ℕ) (x : Fin (2*r)) : Fin (2*r) :=
  if h : x.val % 2 = 0 then
    ⟨x.val+1, by have hx := x.isLt; omega⟩
  else ⟨x.val-1, by have hx := x.isLt; omega⟩

set_option maxHeartbeats 1000000 in
lemma first_val (r : ℕ) (x : Fin (2*r)) :
    (firstFn r x).val = if x.val % 2 = 0 then x.val+1 else x.val-1 := by
  unfold firstFn
  split_ifs <;> rfl

set_option maxHeartbeats 1000000 in
lemma first_involutive (r : ℕ) : Function.Involutive (firstFn r) := by
  intro x
  apply Fin.ext
  simp only [first_val]
  have hx := x.isLt
  split_ifs <;> (try simp_all only [false_or, or_false]) <;> omega

def secondFn (r : ℕ) (x : Fin (2*r)) : Fin (2*r) :=
  if h0 : x.val = 0 ∨ x.val = 2*r-1 then x
  else if h1 : x.val % 2 = 0 then
    ⟨x.val-1, by have hx := x.isLt; omega⟩
  else ⟨x.val+1, by have hx := x.isLt; omega⟩

set_option maxHeartbeats 1000000 in
lemma second_val (r : ℕ) (x : Fin (2*r)) :
    (secondFn r x).val =
      if x.val = 0 ∨ x.val = 2*r-1 then x.val
      else if x.val % 2 = 0 then x.val-1 else x.val+1 := by
  unfold secondFn
  split_ifs <;> rfl

set_option maxHeartbeats 1000000 in
lemma second_involutive (r : ℕ) : Function.Involutive (secondFn r) := by
  intro x
  apply Fin.ext
  simp only [second_val]
  have hx := x.isLt
  split_ifs <;> (try simp_all only [false_or, or_false]) <;> omega

def firstSwap (r : ℕ) : Perm (2*r) :=
  ⟨firstFn r, firstFn r, first_involutive r, first_involutive r⟩
def secondSwap (r : ℕ) : Perm (2*r) :=
  ⟨secondFn r, secondFn r, second_involutive r, second_involutive r⟩
def oscillation (r : ℕ) : Perm (2*r) :=
  (firstSwap r).trans (secondSwap r)

set_option maxHeartbeats 1000000 in
lemma oscillation_first (r : ℕ) (i : Fin (2*r)) :
    oscillation r (firstSwap r i) = secondSwap r i := by
  change secondFn r (firstFn r (firstFn r i)) = secondFn r i
  rw [first_involutive r i]

set_option maxHeartbeats 1000000 in
lemma oscillation_path (r : ℕ) (i j : Fin (2*r)) :
    InvAdj (oscillation r) (firstSwap r i) (firstSwap r j) ↔
      i.val+1 = j.val ∨ j.val+1 = i.val := by
  simp only [InvAdj,oscillation_first]
  change (((firstFn r i).val < (firstFn r j).val ∧
      (secondFn r j).val < (secondFn r i).val) ∨
    ((firstFn r j).val < (firstFn r i).val ∧
      (secondFn r i).val < (secondFn r j).val)) ↔ _
  simp only [first_val,second_val]
  have hi := i.isLt
  have hj := j.isLt
  split_ifs <;> (try simp_all) <;> omega



set_option maxHeartbeats 1000000 in
@[simp] lemma firstSwap_twice (r : ℕ) (x : Fin (2*r)) :
    firstSwap r (firstSwap r x) = x := first_involutive r x

set_option maxHeartbeats 1000000 in
lemma oscillation_adj (r : ℕ) (u v : Fin (2*r)) :
    InvAdj (oscillation r) u v ↔
      (firstSwap r u).val+1 = (firstSwap r v).val ∨
      (firstSwap r v).val+1 = (firstSwap r u).val := by
  simpa using oscillation_path r (firstSwap r u) (firstSwap r v)

set_option maxHeartbeats 1000000 in
lemma neighbors_path_image (r : ℕ) (u : Fin (2*r)) :
    neighbors (oscillation r) (firstSwap r u) =
      (Finset.univ.filter (fun v : Fin (2*r) =>
        u.val+1 = v.val ∨ v.val+1 = u.val)).image (firstSwap r) := by
  ext v
  simp only [neighbors,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
  constructor
  · intro h
    refine ⟨firstSwap r v, ?_, by simp⟩
    exact (oscillation_path r u (firstSwap r v)).mp (by simpa using h)
  · rintro ⟨w,hw,rfl⟩
    exact (oscillation_path r u w).mpr hw

set_option maxHeartbeats 1000000 in
lemma path_neighbor_card (r : ℕ) (u : Fin (2*r)) :
    (Finset.univ.filter (fun v : Fin (2*r) =>
      u.val+1 = v.val ∨ v.val+1 = u.val)).card ≤ 2 := by
  let S := Finset.univ.filter (fun v : Fin (2*r) =>
      u.val+1 = v.val ∨ v.val+1 = u.val)
  have hsub : S.image Fin.val ⊆ {u.val-1,u.val+1} := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨v,hv,rfl⟩
    have h := (Finset.mem_filter.mp hv).2
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  have hc : S.card = (S.image Fin.val).card :=
    (Finset.card_image_of_injective S Fin.val_injective).symm
  change S.card ≤ 2
  rw [hc]
  apply (Finset.card_le_card hsub).trans
  have hne : u.val-1 ≠ u.val+1 := by omega
  simp [hne]

set_option maxHeartbeats 1000000 in
lemma oscillation_degree_le (r : ℕ) (u : Fin (2*r)) :
    (neighbors (oscillation r) u).card ≤ 2 := by
  have hh := path_neighbor_card r (firstSwap r u)
  -- Use the set equality before taking cardinalities.
  have hc := congrArg Finset.card (neighbors_path_image r (firstSwap r u))
  simp only [firstSwap_twice,Finset.card_image_of_injective _ (firstSwap r).injective] at hc
  exact hc.trans_le hh

set_option maxHeartbeats 1000000 in
lemma oscillation_common_le (r : ℕ) (u v : Fin (2*r)) (hne : u ≠ v) :
    ((neighbors (oscillation r) u) ∩ (neighbors (oscillation r) v)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro w hw z hz
  have hw1 := (oscillation_adj r u w).mp (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2
  have hw2 := (oscillation_adj r v w).mp (Finset.mem_filter.mp (Finset.mem_inter.mp hw).2).2
  have hz1 := (oscillation_adj r u z).mp (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).2
  have hz2 := (oscillation_adj r v z).mp (Finset.mem_filter.mp (Finset.mem_inter.mp hz).2).2
  have hval : (firstSwap r u).val ≠ (firstSwap r v).val := by
    intro h
    exact hne ((firstSwap r).injective (Fin.ext h))
  apply (firstSwap r).injective
  apply Fin.ext
  omega

set_option maxHeartbeats 1000000 in
lemma first_displacement (r : ℕ) (u : Fin (2*r)) :
    u.val ≤ (firstSwap r u).val+1 ∧ (firstSwap r u).val ≤ u.val+1 := by
  change u.val ≤ (firstFn r u).val+1 ∧ (firstFn r u).val ≤ u.val+1
  simp only [first_val]
  split_ifs <;> omega

set_option maxHeartbeats 1000000 in
lemma oscillation_band (r : ℕ) (u v : Fin (2*r))
    (h : InvAdj (oscillation r) u v) : u.val ≤ v.val+3 ∧ v.val ≤ u.val+3 := by
  have hh := (oscillation_adj r u v).mp h
  have hu := first_displacement r u
  have hv := first_displacement r v
  omega




set_option maxHeartbeats 1000000 in
lemma invAdj_ne {n : ℕ} {p : Perm n} {i j : Fin n} (h : InvAdj p i j) : i ≠ j := by
  rcases h with h | h <;> intro he <;> subst j <;> exact (lt_irrefl _ h.1)

set_option maxHeartbeats 1000000 in
lemma invAdj_symm {n : ℕ} {p : Perm n} {i j : Fin n} :
    InvAdj p i j ↔ InvAdj p j i := or_comm

def pack {m : ℕ} : Fin m × Fin 10 ≃ Fin (m*10) := finProdFinEquiv

def fiber {m : ℕ} (p : Perm m) (q : Fin m → Perm 10) :
    Fin m × Fin 10 ≃ Fin m × Fin 10 where
  toFun x := (p x.1,q x.1 x.2)
  invFun x := (p.symm x.1,(q (p.symm x.1)).symm x.2)
  left_inv x := by simp
  right_inv x := by simp

def inflate {m : ℕ} (p : Perm m) (q : Fin m → Perm 10) : Perm (m*10) :=
  pack.symm.trans ((fiber p q).trans pack)

set_option maxHeartbeats 1000000 in
@[simp] lemma inflate_pack {m : ℕ} (p : Perm m) (q : Fin m → Perm 10)
    (i : Fin m) (a : Fin 10) :
    inflate p q (pack (i,a)) = pack (p i,q i a) := by
  simp [inflate,fiber]

set_option maxHeartbeats 1000000 in
lemma pack_lt {m : ℕ} (i j : Fin m) (a b : Fin 10) :
    pack (i,a) < pack (j,b) ↔ i < j ∨ i = j ∧ a < b := by
  change a.val+10*i.val < b.val+10*j.val ↔ _
  have ha := a.isLt
  have hb := b.isLt
  constructor
  · intro h
    by_cases hi : i.val < j.val
    · exact Or.inl hi
    · right
      have he : i.val = j.val := by omega
      exact ⟨Fin.ext he, by change a.val < b.val; omega⟩
  · rintro (h | ⟨rfl,h⟩)
    · change i.val < j.val at h
      omega
    · change a.val < b.val at h
      omega

set_option maxHeartbeats 1000000 in
lemma inflate_adj {m : ℕ} (p : Perm m) (q : Fin m → Perm 10)
    (i j : Fin m) (a b : Fin 10) :
    InvAdj (inflate p q) (pack (i,a)) (pack (j,b)) ↔
      (InvAdj p i j ∨ i = j ∧ InvAdj (q i) a b) := by
  simp only [InvAdj,inflate_pack,pack_lt]
  have hp : p i = p j ↔ i = j := p.injective.eq_iff
  have hp' : p j = p i ↔ j = i := p.injective.eq_iff
  rw [hp,hp']
  by_cases he : i = j
  · subst j
    simp
  · have he' : j ≠ i := Ne.symm he
    simp [he,he']

set_option maxHeartbeats 1000000 in
lemma inflate_neighbors {m : ℕ} (p : Perm m) (q : Fin m → Perm 10)
    (i : Fin m) (a : Fin 10) :
    neighbors (inflate p q) (pack (i,a)) =
      (((neighbors p i).product Finset.univ) ∪
        (({i} : Finset (Fin m)).product (neighbors (q i) a))).image pack := by
  classical
  ext v
  obtain ⟨⟨j,b⟩,rfl⟩ := pack.surjective v
  simp only [Finset.product_eq_sprod,neighbors,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,
    Finset.mem_union,Finset.mem_product,Finset.mem_singleton,and_true]
  constructor
  · intro h
    refine ⟨(j,b),?_,rfl⟩
    simpa only [eq_comm] using (inflate_adj p q i j a b).mp h
  · rintro ⟨⟨j',b'⟩,h,he⟩
    have hh := pack.injective he
    cases hh
    exact (inflate_adj p q i j a b).mpr (by simpa only [eq_comm] using h)

set_option maxHeartbeats 1000000 in
lemma inflate_degree {m : ℕ} (p : Perm m) (q : Fin m → Perm 10)
    (i : Fin m) (a : Fin 10) :
    (neighbors (inflate p q) (pack (i,a))).card =
      10*(neighbors p i).card + (neighbors (q i) a).card := by
  classical
  rw [inflate_neighbors,Finset.card_image_of_injective _ pack.injective]
  have hd : Disjoint ((neighbors p i).product (Finset.univ : Finset (Fin 10)))
      (({i} : Finset (Fin m)).product (neighbors (q i) a)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hi := (Finset.mem_product.mp hx).1
    have he := Finset.mem_singleton.mp (Finset.mem_product.mp hy).1
    rw [he] at hi
    exact invAdj_ne (Finset.mem_filter.mp hi).2 rfl
  rw [Finset.card_union_of_disjoint hd]
  simp only [Finset.product_eq_sprod,Finset.card_product,Finset.card_univ,Fintype.card_fin,Finset.card_singleton,
    one_mul]
  omega

set_option maxHeartbeats 1000000 in
lemma inflated_letters_degree {r : ℕ} (w : Fin (2*r) → Fin 3)
    (i : Fin (2*r)) (a : Fin 10) :
    (neighbors (inflate (oscillation r) (fun j => letter (w j))) (pack (i,a))).card ≤ 22 := by
  rw [inflate_degree,letter_regular]
  have h := oscillation_degree_le r i
  omega

set_option maxHeartbeats 1000000 in
lemma inflate_band {m : ℕ} (p : Perm m) (q : Fin m → Perm 10)
    (hp : ∀ i j, InvAdj p i j → i.val ≤ j.val+3 ∧ j.val ≤ i.val+3)
    {u v : Fin (m*10)} (h : InvAdj (inflate p q) u v) :
    u.val ≤ v.val+39 ∧ v.val ≤ u.val+39 := by
  obtain ⟨⟨i,a⟩,rfl⟩ := pack.surjective u
  obtain ⟨⟨j,b⟩,rfl⟩ := pack.surjective v
  have ha := a.isLt
  have hb := b.isLt
  change a.val+10*i.val ≤ b.val+10*j.val+39 ∧
      b.val+10*j.val ≤ a.val+10*i.val+39
  rcases (inflate_adj p q i j a b).mp h with hij | ⟨rfl,_⟩
  · have hh := hp i j hij
    omega
  · omega




set_option maxHeartbeats 1000000 in
lemma common_neighbors_cover {m : ℕ} (p : Perm m) (q : Fin m → Perm 10)
    (i j : Fin m) (a b : Fin 10) :
    (neighbors (inflate p q) (pack (i,a))) ∩
        (neighbors (inflate p q) (pack (j,b))) ⊆
      ((((neighbors p i) ∩ (neighbors p j)).product Finset.univ) ∪
       (({i} : Finset (Fin m)).product (neighbors (q i) a)) ∪
       (({j} : Finset (Fin m)).product (neighbors (q j) b))).image pack := by
  classical
  intro v hv
  obtain ⟨⟨k,c⟩,rfl⟩ := pack.surjective v
  have hu := (inflate_adj p q i k a c).mp (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2
  have hw := (inflate_adj p q j k b c).mp (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2
  apply Finset.mem_image.mpr
  refine ⟨(k,c),?_,rfl⟩
  simp only [Finset.product_eq_sprod,Finset.mem_union,Finset.mem_product,
    Finset.mem_inter,Finset.mem_univ,and_true,Finset.mem_singleton,
    neighbors,Finset.mem_filter,true_and]
  rcases hu with hu | ⟨rfl,hu⟩
  · rcases hw with hw | ⟨rfl,hw⟩
    · exact Or.inl (Or.inl ⟨hu,hw⟩)
    · exact Or.inr ⟨rfl,hw⟩
  · exact Or.inl (Or.inr ⟨rfl,hu⟩)

set_option maxHeartbeats 1000000 in
lemma inflated_letters_common {r : ℕ} (w : Fin (2*r) → Fin 3)
    {i j : Fin (2*r)} (hij : i ≠ j) (a b : Fin 10) :
    ((neighbors (inflate (oscillation r) (fun k => letter (w k))) (pack (i,a))) ∩
     (neighbors (inflate (oscillation r) (fun k => letter (w k))) (pack (j,b)))).card ≤ 14 := by
  classical
  let p := oscillation r
  let q := fun k => letter (w k)
  let A := ((neighbors p i) ∩ (neighbors p j)).product (Finset.univ : Finset (Fin 10))
  let B := ({i} : Finset (Fin (2*r))).product (neighbors (q i) a)
  let C := ({j} : Finset (Fin (2*r))).product (neighbors (q j) b)
  have hsub := common_neighbors_cover p q i j a b
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ pack.injective] at hcard
  have hAB := Finset.card_union_le A B
  have hABC := Finset.card_union_le (A ∪ B) C
  have hAc : A.card ≤ 10 := by
    dsimp [A]
    simp only [Finset.product_eq_sprod,Finset.card_product,Finset.card_univ,Fintype.card_fin]
    have hh := oscillation_common_le r i j hij
    change ((neighbors p i) ∩ (neighbors p j)).card ≤ 1 at hh
    omega
  have hBc : B.card = 2 := by
    simp [B,q,Finset.product_eq_sprod,Finset.card_product,letter_regular]
  have hCc : C.card = 2 := by
    simp [C,q,Finset.product_eq_sprod,Finset.card_product,letter_regular]
  change _ ≤ (A ∪ B ∪ C).card at hcard
  change ((neighbors (inflate p q) (pack (i,a))) ∩
    (neighbors (inflate p q) (pack (j,b)))).card ≤ 14
  omega

set_option maxHeartbeats 1000000 in
lemma same_fiber_difference_cover {m : ℕ} (p : Perm m) (q : Fin m → Perm 10)
    (i : Fin m) (a b : Fin 10) :
    neighbors (inflate p q) (pack (i,a)) \ neighbors (inflate p q) (pack (i,b)) ⊆
      (({i} : Finset (Fin m)).product (neighbors (q i) a)).image pack := by
  classical
  intro v hv
  obtain ⟨⟨j,c⟩,rfl⟩ := pack.surjective v
  have hu := (inflate_adj p q i j a c).mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2
  have hn := (Finset.mem_sdiff.mp hv).2
  have hi : i = j := by
    rcases hu with h | h
    · exact False.elim (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (inflate_adj p q i j b c).mpr (Or.inl h)⟩))
    · exact h.1
  have hac : InvAdj (q i) a c := by
    rcases hu with h | h
    · exact False.elim (invAdj_ne h hi)
    · exact h.2
  refine Finset.mem_image.mpr ⟨(j,c),?_,rfl⟩
  simp only [Finset.product_eq_sprod,Finset.mem_product,Finset.mem_singleton,
    neighbors,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨hi.symm,hac⟩

set_option maxHeartbeats 1000000 in
lemma same_fiber_difference {r : ℕ} (w : Fin (2*r) → Fin 3)
    (i : Fin (2*r)) (a b : Fin 10) :
    ((neighbors (inflate (oscillation r) (fun k => letter (w k))) (pack (i,a))) \
     (neighbors (inflate (oscillation r) (fun k => letter (w k))) (pack (i,b)))).card ≤ 2 := by
  have h := Finset.card_le_card
    (same_fiber_difference_cover (oscillation r) (fun k => letter (w k)) i a b)
  rw [Finset.card_image_of_injective _ pack.injective] at h
  simpa [Finset.product_eq_sprod,Finset.card_product,letter_regular] using h




/- All degrees here are degrees in an induced vertex subset. -/
def retainedNeighbors {n : ℕ} (p : Perm n) (S : Finset (Fin n)) (u : Fin n) :
    Finset (Fin n) := neighbors p u ∩ S

def Good {n : ℕ} (p : Perm n) (S : Finset (Fin n)) (u : Fin n) : Prop :=
  u ∈ S ∧ (retainedNeighbors p S u).card = 22 ∧
    ∀ v ∈ retainedNeighbors p S u, (retainedNeighbors p S v).card = 22

set_option maxHeartbeats 1000000 in
lemma retained_degree_le {n : ℕ} (p : Perm n) (S : Finset (Fin n)) (u : Fin n) :
    (retainedNeighbors p S u).card ≤ (neighbors p u).card :=
  Finset.card_le_card Finset.inter_subset_left

set_option maxHeartbeats 1000000 in
lemma maximal_full_neighbors {n : ℕ} (p : Perm n) (S : Finset (Fin n)) (u : Fin n)
    (hu : (neighbors p u).card ≤ 22) (hm : (retainedNeighbors p S u).card = 22) :
    neighbors p u ⊆ S := by
  have he : retainedNeighbors p S u = neighbors p u :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hm]; exact hu)
  intro v hv
  have hv' : v ∈ retainedNeighbors p S u := he.symm ▸ hv
  exact (Finset.mem_inter.mp hv').2

set_option maxHeartbeats 1000000 in
lemma good_fiber_full {r : ℕ} (w : Fin (2*r) → Fin 3)
    (S : Finset (Fin ((2*r)*10))) (i : Fin (2*r)) (a : Fin 10)
    (hu : Good (inflate (oscillation r) (fun k => letter (w k))) S (pack (i,a))) :
    ∀ b : Fin 10, pack (i,b) ∈ S := by
  let p := oscillation r
  let q := fun k => letter (w k)
  have hmax : ∀ v : Fin ((2*r)*10), (neighbors (inflate p q) v).card ≤ 22 := by
    intro v
    obtain ⟨⟨j,b⟩,rfl⟩ := pack.surjective v
    exact inflated_letters_degree w j b
  have hsource := (retained_degree_le (inflate p q) S (pack (i,a)))
  rw [hu.2.1,inflate_degree,letter_regular] at hsource
  have hbase : 0 < (neighbors p i).card := by omega
  obtain ⟨j,hj⟩ := Finset.card_pos.mp hbase
  have hji := (Finset.mem_filter.mp hj).2
  have hvsource : pack (j,0) ∈ neighbors (inflate p q) (pack (i,a)) := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,(inflate_adj p q i j a 0).mpr (Or.inl hji)⟩
  have husub := maximal_full_neighbors (inflate p q) S (pack (i,a)) (hmax _) hu.2.1
  have hvs : pack (j,0) ∈ retainedNeighbors (inflate p q) S (pack (i,a)) :=
    Finset.mem_inter.mpr ⟨hvsource,husub hvsource⟩
  have hvdeg : (retainedNeighbors (inflate p q) S (pack (j,0))).card = 22 := hu.2.2 _ hvs
  have hvsub := maximal_full_neighbors (inflate p q) S (pack (j,0)) (hmax _) hvdeg
  intro b
  apply hvsub
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _,(inflate_adj p q j i 0 b).mpr (Or.inl (invAdj_symm.mp hji))⟩

set_option maxHeartbeats 1000000 in
lemma retained_difference_subset {n : ℕ} (p : Perm n) (S : Finset (Fin n))
    (u v : Fin n) :
    retainedNeighbors p S u \ retainedNeighbors p S v ⊆ neighbors p u \ neighbors p v := by
  intro z hz
  have hzu := Finset.mem_inter.mp (Finset.mem_sdiff.mp hz).1
  apply Finset.mem_sdiff.mpr
  refine ⟨hzu.1,?_⟩
  intro hzv
  exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_inter.mpr ⟨hzv,hzu.2⟩)

set_option maxHeartbeats 1000000 in
lemma retained_common_subset {n : ℕ} (p : Perm n) (S : Finset (Fin n))
    (u v : Fin n) :
    retainedNeighbors p S u ∩ retainedNeighbors p S v ⊆ neighbors p u ∩ neighbors p v := by
  intro z hz
  exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hz).1).1,
    (Finset.mem_inter.mp (Finset.mem_inter.mp hz).2).1⟩

set_option maxHeartbeats 1000000 in
lemma good_fiber_recognition {r : ℕ} (w : Fin (2*r) → Fin 3)
    (S : Finset (Fin ((2*r)*10))) (i j : Fin (2*r)) (a b : Fin 10)
    (hu : Good (inflate (oscillation r) (fun k => letter (w k))) S (pack (i,a))) :
    (pack (j,b) ∈ S ∧
      ((retainedNeighbors (inflate (oscillation r) (fun k => letter (w k))) S (pack (i,a))) \
       (retainedNeighbors (inflate (oscillation r) (fun k => letter (w k))) S (pack (j,b)))).card ≤ 4)
      ↔ i = j := by
  let p := inflate (oscillation r) (fun k => letter (w k))
  constructor
  · intro hh
    by_contra hij
    have hc := Finset.card_le_card (retained_common_subset p S (pack (i,a)) (pack (j,b)))
    have hc' := inflated_letters_common w hij a b
    have he := Finset.card_sdiff_add_card_inter
      (retainedNeighbors p S (pack (i,a))) (retainedNeighbors p S (pack (j,b)))
    have hd := hu.2.1
    change (retainedNeighbors p S (pack (i,a))).card = 22 at hd
    have hsmall := hh.2
    change ((retainedNeighbors p S (pack (i,a))) \ (retainedNeighbors p S (pack (j,b)))).card ≤ 4 at hsmall
    dsimp [p] at hc he hd hsmall
    omega
  · rintro rfl
    refine ⟨good_fiber_full w S i a hu b,?_⟩
    have hc := Finset.card_le_card (retained_difference_subset p S (pack (i,a)) (pack (i,b)))
    have hs := same_fiber_difference w i a b
    dsimp [p] at hc
    omega


end PatternPath

namespace PatternDecode
open PatternCore

def FitsLetter {n : ℕ} (p : Perm n) (T : Finset (Fin n)) (c : Fin 3) : Prop :=
  ∃ e : Fin 10 ↪o Fin n, Set.range e = (T : Set (Fin n)) ∧
    SameRel (PatternPath.letter c) p e

set_option maxHeartbeats 1000000 in
lemma fits_unique {n : ℕ} {p : Perm n} {T : Finset (Fin n)} {c d : Fin 3}
    (hc : FitsLetter p T c) (hd : FitsLetter p T d) : c = d := by
  obtain ⟨e,he,hce⟩ := hc
  obtain ⟨f,hf,hdf⟩ := hd
  have hef : e = f := OrderEmbedding.range_inj.mp (he.trans hf.symm)
  subst f
  exact PatternPath.letter_injective (sameRel_unique p e hce hdf)

noncomputable def decode {n : ℕ} (p : Perm n) (T : Finset (Fin n)) : Option (Fin 3) := by
  classical
  exact if h : ∃ c, FitsLetter p T c then some h.choose else none

set_option maxHeartbeats 1000000 in
lemma decode_of_fits {n : ℕ} {p : Perm n} {T : Finset (Fin n)} {c : Fin 3}
    (hc : FitsLetter p T c) : decode p T = some c := by
  have hex : ∃ c, FitsLetter p T c := ⟨c,hc⟩
  rw [decode,dif_pos hex]
  congr 1
  exact fits_unique hex.choose_spec hc

noncomputable def twins {n : ℕ} (p : Perm n) (u : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v => ((PatternPath.neighbors p u) \ (PatternPath.neighbors p v)).card ≤ 4)

noncomputable def localDecode {n : ℕ} (p : Perm n) (u : Fin n) : Option (Fin 3) := by
  classical
  exact if PatternPath.Good p Finset.univ u then decode p (twins p u) else none

noncomputable def xWeight {n : ℕ} (p : Perm n) (u : Fin n) : ℝ :=
  match localDecode p u with
  | some c => if c = 1 ∨ c = 2 then 1 else 0
  | none => 0

noncomputable def yWeight {n : ℕ} (p : Perm n) (u : Fin n) : ℝ :=
  match localDecode p u with
  | some c => if c = 2 then 1 else 0
  | none => 0

set_option maxHeartbeats 1000000 in
lemma xWeight_bounds {n : ℕ} (p : Perm n) (u : Fin n) :
    xWeight p u ∈ Set.Icc (0 : ℝ) 1 := by
  unfold xWeight
  split <;> simp only [Set.mem_Icc]
  · split_ifs <;> constructor <;> norm_num
  · constructor <;> norm_num

set_option maxHeartbeats 1000000 in
lemma yWeight_bounds {n : ℕ} (p : Perm n) (u : Fin n) :
    yWeight p u ∈ Set.Icc (0 : ℝ) 1 := by
  unfold yWeight
  split <;> simp only [Set.mem_Icc]
  · split_ifs <;> constructor <;> norm_num
  · constructor <;> norm_num

end PatternDecode

namespace PatternDecode
open PatternCore PatternPath

noncomputable def twinsIn {n : ℕ} (p : PatternCore.Perm n) (S : Finset (Fin n)) (u : Fin n) :
    Finset (Fin n) := by
  classical
  exact S.filter (fun v => ((retainedNeighbors p S u) \ (retainedNeighbors p S v)).card ≤ 4)

def fiberEmbedding {m : ℕ} (i : Fin m) : Fin 10 ↪o Fin (m*10) :=
  OrderEmbedding.ofStrictMono (fun a => pack (i,a)) (by
    intro a b hab
    exact (pack_lt i i a b).mpr (Or.inr ⟨rfl,hab⟩))

set_option maxHeartbeats 1000000 in
@[simp] lemma fiberEmbedding_apply {m : ℕ} (i : Fin m) (a : Fin 10) :
    fiberEmbedding i a = pack (i,a) := rfl

set_option maxHeartbeats 1000000 in
lemma fiber_sameRel {m : ℕ} (p : PatternCore.Perm m) (q : Fin m → PatternCore.Perm 10)
    (i : Fin m) : SameRel (q i) (inflate p q) (fiberEmbedding i) := by
  intro a b
  simp only [fiberEmbedding_apply,inflate_pack,pack_lt,lt_self_iff_false,or_false,
    false_or,true_and]

set_option maxHeartbeats 1000000 in
lemma good_fiber_fits {r : ℕ} (w : Fin (2*r) → Fin 3)
    (S : Finset (Fin ((2*r)*10))) (i : Fin (2*r)) (a : Fin 10)
    (hu : Good (inflate (oscillation r) (fun k => letter (w k))) S (pack (i,a))) :
    FitsLetter (inflate (oscillation r) (fun k => letter (w k)))
      (twinsIn (inflate (oscillation r) (fun k => letter (w k))) S (pack (i,a))) (w i) := by
  classical
  refine ⟨fiberEmbedding i,?_,fiber_sameRel (oscillation r) (fun k => letter (w k)) i⟩
  ext v
  obtain ⟨⟨j,b⟩,rfl⟩ := pack.surjective v
  simp only [Set.mem_range,twinsIn,Finset.mem_coe,Finset.mem_filter,Set.mem_setOf_eq]
  rw [good_fiber_recognition w S i j a b hu]
  constructor
  · rintro ⟨c,hc⟩
    have hh : (i,c) = (j,b) := pack.injective hc
    exact congrArg Prod.fst hh
  · rintro rfl
    exact ⟨b,rfl⟩

noncomputable def factorEmbedding {a b c : ℕ} (e : Fin a ↪o Fin b) (f : Fin c ↪o Fin b)
    (hsub : Set.range f ⊆ Set.range e) : Fin c ↪o Fin a := by
  let h : Fin c → Fin a := fun i => (Equiv.ofInjective e e.injective).symm
    ⟨f i,hsub ⟨i,rfl⟩⟩
  have hh : ∀ i, e (h i) = f i := fun i =>
    Equiv.apply_ofInjective_symm e.injective ⟨f i,hsub ⟨i,rfl⟩⟩
  apply OrderEmbedding.ofStrictMono h
  intro i j hij
  apply e.lt_iff_lt.mp
  rw [hh,hh]
  exact f.strictMono hij

set_option maxHeartbeats 1000000 in
lemma factorEmbedding_apply {a b c : ℕ} (e : Fin a ↪o Fin b) (f : Fin c ↪o Fin b)
    (hsub : Set.range f ⊆ Set.range e) (i : Fin c) :
    e (factorEmbedding e f hsub i) = f i := by
  exact Equiv.apply_ofInjective_symm e.injective ⟨f i,hsub ⟨i,rfl⟩⟩

end PatternDecode

namespace PatternPath
open scoped BigOperators

noncomputable def badVertices {n : ℕ} (p : Perm n) (S : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact S.filter (fun u => (retainedNeighbors p S u).card < 22)

noncomputable def nonGood {n : ℕ} (p : Perm n) (S : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact S.filter (fun u => ¬ Good p S u)

set_option maxHeartbeats 1000000 in
lemma nonGood_cover {n : ℕ} (p : Perm n) (S : Finset (Fin n))
    (hmax : ∀ u, (retainedNeighbors p S u).card ≤ 22) :
    nonGood p S ⊆ badVertices p S ∪ (badVertices p S).biUnion (retainedNeighbors p S) := by
  classical
  intro u hu
  have hus := (Finset.mem_filter.mp hu).1
  have hng := (Finset.mem_filter.mp hu).2
  by_cases hlt : (retainedNeighbors p S u).card < 22
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hus,hlt⟩)
  · have hudeg : (retainedNeighbors p S u).card = 22 := by have := hmax u; omega
    have hex : ∃ v ∈ retainedNeighbors p S u, (retainedNeighbors p S v).card < 22 := by
      by_contra hh
      apply hng
      refine ⟨hus,hudeg,?_⟩
      intro v hv
      have hle := hmax v
      by_contra hne
      exact hh ⟨v,hv,by omega⟩
    obtain ⟨v,hv,hvdeg⟩ := hex
    have hvs := (Finset.mem_inter.mp hv).2
    apply Finset.mem_union_right
    apply Finset.mem_biUnion.mpr
    refine ⟨v,Finset.mem_filter.mpr ⟨hvs,hvdeg⟩,?_⟩
    apply Finset.mem_inter.mpr
    refine ⟨?_,hus⟩
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,invAdj_symm.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2⟩

set_option maxHeartbeats 1000000 in
lemma nonGood_bound {n : ℕ} (p : Perm n) (S : Finset (Fin n))
    (hmax : ∀ u, (retainedNeighbors p S u).card ≤ 22) :
    (nonGood p S).card ≤ 23*(badVertices p S).card := by
  have hcov := Finset.card_le_card (nonGood_cover p S hmax)
  have hu := Finset.card_union_le (badVertices p S)
    ((badVertices p S).biUnion (retainedNeighbors p S))
  have hb := Finset.card_biUnion_le (s := badVertices p S) (t := retainedNeighbors p S)
  have hsum := Finset.sum_le_sum (s := badVertices p S) (fun u _ => hmax u)
  simp only [Finset.sum_const,Nat.nsmul_eq_mul] at hsum
  omega

set_option maxHeartbeats 1000000 in
lemma bad_degree_budget {n : ℕ} (p : Perm n) (S : Finset (Fin n)) :
    (badVertices p S).card ≤ S.sum (fun u => 22-(retainedNeighbors p S u).card) := by
  classical
  calc
    _ = S.sum (fun u => if (retainedNeighbors p S u).card < 22 then 1 else 0) := by
      simp [badVertices]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro u hu
      split_ifs <;> omega


end PatternPath

namespace PatternTransport
open PatternCore PatternPath

set_option maxHeartbeats 1000000 in
lemma adjacency {k n : ℕ} {p : PatternCore.Perm k} {host : PatternCore.Perm n}
    {e : Fin k ↪o Fin n} (he : SameRel p host e) (i j : Fin k) :
    InvAdj p i j ↔ InvAdj host (e i) (e j) := by
  constructor
  · rintro (h | h)
    · exact Or.inl ⟨e.strictMono h.1,(he j i).mp h.2⟩
    · exact Or.inr ⟨e.strictMono h.1,(he i j).mp h.2⟩
  · rintro (h | h)
    · exact Or.inl ⟨e.lt_iff_lt.mp h.1,(he j i).mpr h.2⟩
    · exact Or.inr ⟨e.lt_iff_lt.mp h.1,(he i j).mpr h.2⟩

set_option maxHeartbeats 1000000 in
lemma embedding_gap {k n : ℕ} (e : Fin k ↪o Fin n) (i j : Fin k) :
    j.val-i.val ≤ (e j).val-(e i).val := by
  classical
  have hs : (Finset.Ico i j).image e ⊆ Finset.Ico (e i) (e j) := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
    have hh := Finset.mem_Ico.mp hu
    exact Finset.mem_Ico.mpr ⟨e.monotone hh.1,e.strictMono hh.2⟩
  have hc := Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ e.injective,Fin.card_Ico,Fin.card_Ico] at hc
  exact hc

set_option maxHeartbeats 1000000 in
lemma inherited_band {k n : ℕ} {p : PatternCore.Perm k} {host : PatternCore.Perm n}
    {e : Fin k ↪o Fin n} (he : SameRel p host e) (B : ℕ)
    (hband : ∀ i j, InvAdj host i j → i.val ≤ j.val+B ∧ j.val ≤ i.val+B)
    {i j : Fin k} (hij : InvAdj p i j) : i.val ≤ j.val+B ∧ j.val ≤ i.val+B := by
  have hsource := hband (e i) (e j) ((adjacency he i j).mp hij)
  have h1 := embedding_gap e i j
  have h2 := embedding_gap e j i
  omega

set_option maxHeartbeats 1000000 in
lemma neighbors_image {k n : ℕ} {p : PatternCore.Perm k} {host : PatternCore.Perm n}
    {e : Fin k ↪o Fin n} (he : SameRel p host e) (u : Fin k) :
    (neighbors p u).image e = retainedNeighbors host (Finset.univ.image e) (e u) := by
  classical
  ext v
  constructor
  · intro hv
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
    apply Finset.mem_inter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (adjacency he u j).mp (Finset.mem_filter.mp hj).2⟩,?_⟩
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  · intro hv
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hv).2
    apply Finset.mem_image.mpr
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (adjacency he u j).mpr (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2⟩,rfl⟩

set_option maxHeartbeats 1000000 in
lemma degree_eq {k n : ℕ} {p : PatternCore.Perm k} {host : PatternCore.Perm n}
    {e : Fin k ↪o Fin n} (he : SameRel p host e) (u : Fin k) :
    (neighbors p u).card = (retainedNeighbors host (Finset.univ.image e) (e u)).card := by
  rw [← neighbors_image he u,Finset.card_image_of_injective _ e.injective]

set_option maxHeartbeats 1000000 in
lemma good_iff {k n : ℕ} {p : PatternCore.Perm k} {host : PatternCore.Perm n}
    {e : Fin k ↪o Fin n} (he : SameRel p host e) (u : Fin k) :
    Good p Finset.univ u ↔ Good host (Finset.univ.image e) (e u) := by
  classical
  simp only [Good,retainedNeighbors,Finset.inter_univ,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨hu,hn⟩
    refine ⟨Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩,?_,?_⟩
    · exact (degree_eq he u) ▸ hu
    · intro v hv
      have hv' : v ∈ (neighbors p u).image e := by
        rw [neighbors_image he u]
        exact hv
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv'
      exact (degree_eq he j) ▸ hn j hj
  · rintro ⟨hu,hd,hn⟩
    refine ⟨(degree_eq he u).symm ▸ hd,?_⟩
    intro j hj
    rw [degree_eq he j]
    apply hn (e j)
    change e j ∈ retainedNeighbors host (Finset.univ.image e) (e u)
    rw [← neighbors_image he u]
    exact Finset.mem_image.mpr ⟨j,hj,rfl⟩

end PatternTransport

namespace PatternTransport
open PatternCore PatternPath PatternDecode

set_option maxHeartbeats 1000000 in
lemma difference_degree_eq {k n : ℕ} {p : PatternCore.Perm k} {host : PatternCore.Perm n}
    {e : Fin k ↪o Fin n} (he : SameRel p host e) (u v : Fin k) :
    ((neighbors p u) \ (neighbors p v)).card =
      ((retainedNeighbors host (Finset.univ.image e) (e u)) \
       (retainedNeighbors host (Finset.univ.image e) (e v))).card := by
  rw [← neighbors_image he u,← neighbors_image he v,
    ← Finset.image_sdiff _ _ e.injective,Finset.card_image_of_injective _ e.injective]

set_option maxHeartbeats 1000000 in
lemma twins_image {k n : ℕ} {p : PatternCore.Perm k} {host : PatternCore.Perm n}
    {e : Fin k ↪o Fin n} (he : SameRel p host e) (u : Fin k) :
    (twins p u).image e = twinsIn host (Finset.univ.image e) (e u) := by
  classical
  ext v
  constructor
  · intro hv
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,?_⟩
    rw [← difference_degree_eq he u j]
    exact (Finset.mem_filter.mp hj).2
  · intro hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hv).1
    apply Finset.mem_image.mpr
    refine ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
    rw [difference_degree_eq he u j]
    exact (Finset.mem_filter.mp hv).2

set_option maxHeartbeats 1000000 in
lemma fits_pullback {k n : ℕ} {p : PatternCore.Perm k} {host : PatternCore.Perm n}
    {e : Fin k ↪o Fin n} (he : SameRel p host e) (u : Fin k) (c : Fin 3)
    (hc : FitsLetter host (twinsIn host (Finset.univ.image e) (e u)) c) :
    FitsLetter p (twins p u) c := by
  classical
  obtain ⟨f,hfr,hfrel⟩ := hc
  have hsub : Set.range f ⊆ Set.range e := by
    intro v hv
    have hv' : v ∈ twinsIn host (Finset.univ.image e) (e u) := by
      change v ∈ (twinsIn host (Finset.univ.image e) (e u) : Set (Fin n))
      rw [← hfr]
      exact hv
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hv').1
    exact ⟨j,hj⟩
  let g := factorEmbedding e f hsub
  have heg : ∀ a, e (g a) = f a := factorEmbedding_apply e f hsub
  have hleft : e '' Set.range g = Set.range f := by
    ext v
    constructor
    · rintro ⟨j,⟨a,rfl⟩,rfl⟩
      exact ⟨a,(heg a).symm⟩
    · rintro ⟨a,rfl⟩
      exact ⟨g a,⟨a,rfl⟩,heg a⟩
  have hright : e '' (twins p u : Set (Fin k)) =
      (twinsIn host (Finset.univ.image e) (e u) : Set (Fin n)) := by
    rw [← Finset.coe_image,twins_image he u]
  have hgr : Set.range g = (twins p u : Set (Fin k)) := by
    apply e.injective.image_injective
    exact hleft.trans (hfr.trans hright.symm)
  refine ⟨g,hgr,?_⟩
  intro a b
  have hq := he (g a) (g b)
  rw [heg,heg] at hq
  exact (hfrel a b).trans hq.symm

end PatternTransport


namespace PatternCore
open scoped BigOperators

def window {k n : ℕ} (start : ℕ) (fits : start+k ≤ n) : Fin k → Fin n :=
  fun i => ⟨start+i.val,by have hi := i.isLt; omega⟩

def windowEmb {k n : ℕ} (start : ℕ) (fits : start+k ≤ n) : Fin k ↪o Fin n :=
  OrderEmbedding.ofStrictMono (window start fits) (by
    intro i j hij
    change start+i.val < start+j.val
    exact Nat.add_lt_add_left hij start)

noncomputable def atPattern {k n : ℕ} (host : Perm n) (start : ℕ) : Perm k :=
  if h : start+k ≤ n then standardize host (windowEmb start h) else Equiv.refl _

set_option maxHeartbeats 1000000 in
lemma atPattern_sameRel {k n : ℕ} (host : Perm n) (start : ℕ) (h : start+k ≤ n) :
    SameRel (atPattern host start) host (window start h) := by
  rw [atPattern,dif_pos h]
  exact standardize_sameRel host (windowEmb start h)

noncomputable def occurrences {k n : ℕ} (pattern : Perm k) (host : Perm n) : Finset ℕ := by
  classical
  exact (Finset.range (n+1-k)).filter (fun s => atPattern host s = pattern)

set_option maxHeartbeats 1000000 in
lemma occurrence_set {k n : ℕ} (pattern : Perm k) (host : Perm n) :
    {start : ℕ | ∃ fits : start+k ≤ n, SameRel pattern host (window start fits)} =
      (occurrences pattern host : Set ℕ) := by
  classical
  ext start
  simp only [occurrences,Finset.mem_coe,Finset.mem_filter,Finset.mem_range,Set.mem_setOf_eq]
  constructor
  · rintro ⟨h,he⟩
    refine ⟨by omega,?_⟩
    exact sameRel_unique host (window start h) (atPattern_sameRel host start h) he
  · rintro ⟨hs,he⟩
    have h : start+k ≤ n := by omega
    exact ⟨h,he ▸ atPattern_sameRel host start h⟩

noncomputable def frequency {k n : ℕ} (pattern : Perm k) (host : Perm n) : ℝ :=
  ({start : ℕ | ∃ fits : start+k ≤ n, SameRel pattern host (window start fits)}.ncard : ℝ) / n

set_option maxHeartbeats 1000000 in
lemma frequency_eq {k n : ℕ} (pattern : Perm k) (host : Perm n) :
    frequency pattern host = ((occurrences pattern host).card : ℝ) / n := by
  rw [frequency,occurrence_set,Set.ncard_coe_finset]

set_option maxHeartbeats 1000000 in
lemma frequency_bounds {k n : ℕ} (hk : 1 ≤ k) (pattern : Perm k) (host : Perm n) :
    frequency pattern host ∈ Set.Icc (0 : ℝ) 1 := by
  rw [frequency_eq]
  have hc : (occurrences pattern host).card ≤ n := by
    have h := Finset.card_le_card (Finset.filter_subset
      (fun s => atPattern host s = pattern) (Finset.range (n+1-k)))
    rw [Finset.card_range] at h
    change (occurrences pattern host).card ≤ n
    exact h.trans (by omega)
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),?_⟩
  by_cases hn : n = 0
  · simp [hn]
  · apply (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hn)).mpr
    exact_mod_cast hc

noncomputable def observable {k : ℕ} (w : Perm k → ℝ) : (Perm k → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ pat, w pat * v pat
  map_add' u v := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' a v := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

set_option maxHeartbeats 1000000 in
lemma observable_frequency {k n : ℕ} (w : Perm k → ℝ) (host : Perm n) :
    observable w (fun pat => frequency pat host) =
      (∑ s ∈ Finset.range (n+1-k), w (atPattern host s)) / n := by
  classical
  change (∑ pat, w pat * frequency pat host) = _
  simp_rw [frequency_eq,← mul_div_assoc]
  rw [← Finset.sum_div]
  congr 1
  have hc : ∀ pat : Perm k, ((occurrences pat host).card : ℝ) =
      ∑ s ∈ Finset.range (n+1-k), if atPattern host s = pat then (1 : ℝ) else 0 := by
    intro pat
    simp [occurrences]
  simp_rw [hc,Finset.mul_sum,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  simp



end PatternCore

namespace PatternWindow
open PatternCore PatternPath PatternTransport

set_option maxHeartbeats 1000000 in
lemma window_mem {k n : ℕ} (start : ℕ) (fits : start+k ≤ n) (v : Fin n) :
    v ∈ Finset.univ.image (windowEmb start fits) ↔ start ≤ v.val ∧ v.val < start+k := by
  constructor
  · intro hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    change start ≤ start+i.val ∧ start+i.val < start+k
    have hi := i.isLt
    omega
  · rintro ⟨hv1,hv2⟩
    let i : Fin k := ⟨v.val-start,by omega⟩
    refine Finset.mem_image.mpr ⟨i,Finset.mem_univ _,?_⟩
    apply Fin.ext
    change start+(v.val-start)=v.val
    omega

abbrev center : Fin 201 := ⟨100,by decide⟩

set_option maxHeartbeats 1000000 in
lemma center_neighbors_inside {n : ℕ} (p : PatternCore.Perm n)
    (hband : ∀ i j, InvAdj p i j → i.val ≤ j.val+39 ∧ j.val ≤ i.val+39)
    (start : ℕ) (fits : start+201 ≤ n) :
    neighbors p (windowEmb start fits center) ⊆ Finset.univ.image (windowEmb start fits) := by
  intro v hv
  have hh := hband _ _ (Finset.mem_filter.mp hv).2
  apply (window_mem start fits v).mpr
  change start+100 ≤ v.val+39 ∧ v.val ≤ start+100+39 at hh
  omega

set_option maxHeartbeats 1000000 in
lemma second_neighbors_inside {n : ℕ} (p : PatternCore.Perm n)
    (hband : ∀ i j, InvAdj p i j → i.val ≤ j.val+39 ∧ j.val ≤ i.val+39)
    (start : ℕ) (fits : start+201 ≤ n) {v : Fin n}
    (hv : v ∈ neighbors p (windowEmb start fits center)) :
    neighbors p v ⊆ Finset.univ.image (windowEmb start fits) := by
  intro z hz
  have hh := hband _ _ (Finset.mem_filter.mp hv).2
  have hh' := hband _ _ (Finset.mem_filter.mp hz).2
  apply (window_mem start fits z).mpr
  change start+100 ≤ v.val+39 ∧ v.val ≤ start+100+39 at hh
  omega

set_option maxHeartbeats 1000000 in
lemma window_degree {n : ℕ} (p : PatternCore.Perm n)
    (hband : ∀ i j, InvAdj p i j → i.val ≤ j.val+39 ∧ j.val ≤ i.val+39)
    (start : ℕ) (fits : start+201 ≤ n) :
    (neighbors (atPattern p start : PatternCore.Perm 201) center).card =
      (neighbors p (windowEmb start fits center)).card := by
  have he : SameRel (atPattern p start : PatternCore.Perm 201) p (windowEmb start fits) :=
    atPattern_sameRel p start fits
  rw [degree_eq he center]
  unfold retainedNeighbors
  rw [Finset.inter_eq_left.mpr (center_neighbors_inside p hband start fits)]

set_option maxHeartbeats 1000000 in
lemma window_good {n : ℕ} (p : PatternCore.Perm n)
    (hband : ∀ i j, InvAdj p i j → i.val ≤ j.val+39 ∧ j.val ≤ i.val+39)
    (start : ℕ) (fits : start+201 ≤ n) :
    Good (atPattern p start : PatternCore.Perm 201) Finset.univ center ↔
      Good p Finset.univ (windowEmb start fits center) := by
  have he : SameRel (atPattern p start : PatternCore.Perm 201) p (windowEmb start fits) :=
    atPattern_sameRel p start fits
  rw [good_iff he center]
  let S := Finset.univ.image (windowEmb start fits)
  have hc := center_neighbors_inside p hband start fits
  have hec : neighbors p (windowEmb start fits center) ∩ S =
      neighbors p (windowEmb start fits center) := Finset.inter_eq_left.mpr hc
  simp only [Good,retainedNeighbors,Finset.inter_univ]
  rw [hec]
  constructor
  · rintro ⟨hu,hd,hn⟩
    refine ⟨Finset.mem_univ _,hd,?_⟩
    intro v hv
    have hnv := hn v hv
    rw [Finset.inter_eq_left.mpr (second_neighbors_inside p hband start fits hv)] at hnv
    exact hnv
  · rintro ⟨hu,hd,hn⟩
    refine ⟨Finset.mem_image.mpr ⟨center,Finset.mem_univ _,rfl⟩,hd,?_⟩
    intro v hv
    rw [Finset.inter_eq_left.mpr (second_neighbors_inside p hband start fits hv)]
    exact hn v hv

end PatternWindow


namespace PatternCore

/- The direct-sum operation is definitionally the target's blockSum false. -/
def directSum {m n : ℕ} (p : Perm m) (q : Perm n) : Perm (m+n) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr p q).trans finSumFinEquiv)

set_option maxHeartbeats 1000000 in
@[simp] lemma directSum_left {m n : ℕ} (p : Perm m) (q : Perm n) (i : Fin m) :
    directSum p q (Fin.castAdd n i) = Fin.castAdd n (p i) := by
  simp [directSum]

set_option maxHeartbeats 1000000 in
@[simp] lemma directSum_right {m n : ℕ} (p : Perm m) (q : Perm n) (i : Fin n) :
    directSum p q (Fin.natAdd m i) = Fin.natAdd m (q i) := by
  simp [directSum]

def sumPositions {k l m n : ℕ} (e : Fin k ↪o Fin m) (f : Fin l ↪o Fin n) :
    Fin (k+l) ↪o Fin (m+n) := by
  let g : Fin (k+l) → Fin (m+n) :=
    fun i => finSumFinEquiv (Sum.map e f (finSumFinEquiv.symm i))
  apply OrderEmbedding.ofStrictMono g
  intro i j hij
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      have he : i < j := by simpa only [finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,Fin.lt_def,Fin.val_castAdd,Fin.val_natAdd,Nat.add_lt_add_iff_left] using hij
      simpa only [g,Equiv.symm_apply_apply,finSumFinEquiv_symm_apply_castAdd,Sum.map_inl,finSumFinEquiv_apply_left,Fin.lt_def,Fin.val_castAdd] using e.strictMono he
    | inr j =>
      change (g (Fin.castAdd l i)).val < (g (Fin.natAdd k j)).val
      simp only [g,finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd,
        Sum.map_inl,Sum.map_inr,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,
        Fin.val_castAdd,Fin.val_natAdd]
      have hi := (e i).isLt
      omega
  | inr i =>
    cases j with
    | inl j =>
      simp only [finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,
        Fin.lt_def,Fin.val_castAdd,Fin.val_natAdd] at hij
      have hj := j.isLt
      omega
    | inr j =>
      have he : i < j := by simpa only [finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,Fin.lt_def,Fin.val_castAdd,Fin.val_natAdd,Nat.add_lt_add_iff_left] using hij
      simpa only [g,Equiv.symm_apply_apply,finSumFinEquiv_symm_apply_natAdd,Sum.map_inr,finSumFinEquiv_apply_right,Fin.lt_def,Fin.val_natAdd,Nat.add_lt_add_iff_left] using f.strictMono he

set_option maxHeartbeats 1000000 in
@[simp] lemma sumPositions_left {k l m n : ℕ} (e : Fin k ↪o Fin m) (f : Fin l ↪o Fin n)
    (i : Fin k) : sumPositions e f (Fin.castAdd l i) = Fin.castAdd n (e i) := by
  change finSumFinEquiv (Sum.map e f (finSumFinEquiv.symm _)) = _
  simp

set_option maxHeartbeats 1000000 in
@[simp] lemma sumPositions_right {k l m n : ℕ} (e : Fin k ↪o Fin m) (f : Fin l ↪o Fin n)
    (i : Fin l) : sumPositions e f (Fin.natAdd k i) = Fin.natAdd m (f i) := by
  change finSumFinEquiv (Sum.map e f (finSumFinEquiv.symm _)) = _
  simp

set_option maxHeartbeats 1000000 in
lemma sameRel_directSum {k l m n : ℕ} {p : Perm k} {q : Perm l} {P : Perm m} {Q : Perm n}
    {e : Fin k ↪o Fin m} {f : Fin l ↪o Fin n}
    (he : SameRel p P e) (hf : SameRel q Q f) :
    SameRel (directSum p q) (directSum P Q) (sumPositions e f) := by
  intro i j
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases i with
  | inl i =>
    cases j with
    | inl j => simpa only [finSumFinEquiv_apply_left,directSum_left,sumPositions_left,Fin.lt_def,Fin.val_castAdd] using he i j
    | inr j =>
      simp only [finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,directSum_left,
        directSum_right,sumPositions_left,sumPositions_right,Fin.lt_def,
        Fin.val_castAdd,Fin.val_natAdd]
      have hi := (p i).isLt
      have hP := (P (e i)).isLt
      constructor <;> intro _ <;> omega
  | inr i =>
    cases j with
    | inl j =>
      simp only [finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,directSum_left,
        directSum_right,sumPositions_left,sumPositions_right,Fin.lt_def,
        Fin.val_castAdd,Fin.val_natAdd]
      have hj := (p j).isLt
      have hQ := (P (e j)).isLt
      constructor <;> intro h <;> omega
    | inr j => simpa only [finSumFinEquiv_apply_right,directSum_right,sumPositions_right,Fin.lt_def,Fin.val_natAdd,Nat.add_lt_add_iff_left] using hf i j

set_option maxHeartbeats 1000000 in
lemma isPattern_directSum {k l m n : ℕ} {p : Perm k} {q : Perm l} {P : Perm m} {Q : Perm n}
    (he : IsPattern p P) (hf : IsPattern q Q) :
    IsPattern (directSum p q) (directSum P Q) := by
  obtain ⟨e,he⟩ := he
  obtain ⟨f,hf⟩ := hf
  exact ⟨sumPositions e f,sameRel_directSum he hf⟩


end PatternCore


/- Own greedy-word ingredient. No root proof and no submission. -/
namespace PatternBalanced
open scoped BigOperators

noncomputable def load (p : Fin 3 → ℝ) (c : Fin 3 → ℕ) (i : Fin 3) : ℝ :=
  (c i : ℝ) / p i

noncomputable def choose (p : Fin 3 → ℝ) (c : Fin 3 → ℕ) : Fin 3 :=
  if load p c 0 ≤ load p c 1 then
    if load p c 0 ≤ load p c 2 then 0 else 2
  else if load p c 1 ≤ load p c 2 then 1 else 2

set_option maxHeartbeats 1000000 in
lemma choose_min (p : Fin 3 → ℝ) (c : Fin 3 → ℕ) (i : Fin 3) :
    load p c (choose p c) ≤ load p c i := by
  fin_cases i
  · change load p c (choose p c) ≤ load p c 0
    unfold choose
    split_ifs <;> linarith
  · change load p c (choose p c) ≤ load p c 1
    unfold choose
    split_ifs <;> linarith
  · change load p c (choose p c) ≤ load p c 2
    unfold choose
    split_ifs <;> linarith

noncomputable def counts (p : Fin 3 → ℝ) : ℕ → Fin 3 → ℕ
  | 0 => fun _ => 0
  | n+1 => fun i => counts p n i + if i = choose p (counts p n) then 1 else 0

noncomputable def word (p : Fin 3 → ℝ) (n : ℕ) : Fin 3 :=
  choose p (counts p n)

set_option maxHeartbeats 1000000 in
lemma counts_sum (p : Fin 3 → ℝ) (n : ℕ) : ∑ i, counts p n i = n := by
  induction n with
  | zero => simp [counts]
  | succ n ih => simp [counts, Finset.sum_add_distrib, ih]

set_option maxHeartbeats 1000000 in
lemma load_update (p : Fin 3 → ℝ) (c : Fin 3 → ℕ) (a i : Fin 3) :
    load p (fun j => c j + if j = a then 1 else 0) i =
      load p c i + if i = a then 1 / p i else 0 := by
  by_cases h : i = a <;> simp [load, h, add_div]

set_option maxHeartbeats 1000000 in
lemma positive {p : Fin 3 → ℝ} (hp : ∀ i, (1/9 : ℝ) ≤ p i) (i : Fin 3) :
    0 < p i := by have := hp i; linarith

set_option maxHeartbeats 1000000 in
lemma reciprocal_le {p : Fin 3 → ℝ} (hp : ∀ i, (1/9 : ℝ) ≤ p i) (i : Fin 3) :
    1 / p i ≤ 9 := by
  apply (div_le_iff₀ (positive hp i)).mpr
  have := hp i
  linarith

set_option maxHeartbeats 1000000 in
lemma load_spread {p : Fin 3 → ℝ} (hp : ∀ i, (1/9 : ℝ) ≤ p i) (n : ℕ) :
    ∀ i j, load p (counts p n) i ≤ load p (counts p n) j + 9 := by
  induction n with
  | zero => simp [counts, load]
  | succ n ih =>
    intro i j
    let c := counts p n
    let a := choose p c
    change load p (fun q => c q + if q = a then 1 else 0) i ≤
      load p (fun q => c q + if q = a then 1 else 0) j + 9
    rw [load_update, load_update]
    have hij : load p c i ≤ load p c j + 9 := ih i j
    by_cases hi : i = a
    · by_cases hj : j = a
      · rw [hi,hj]
        simp
      · have hmin : load p c i ≤ load p c j := by
          simpa only [hi] using choose_min p c j
        have hinv := reciprocal_le hp i
        simp only [if_pos hi,if_neg hj,add_zero]
        linarith
    · by_cases hj : j = a
      · have hpos : 0 ≤ 1 / p j := le_of_lt (one_div_pos.mpr (positive hp j))
        simp only [if_neg hi,if_pos hj,add_zero]
        linarith
      · simpa only [if_neg hi,if_neg hj,add_zero] using hij

set_option maxHeartbeats 1000000 in
lemma weighted_load_sum {p : Fin 3 → ℝ} (hp : ∀ i, (1/9 : ℝ) ≤ p i) (n : ℕ) :
    ∑ i, p i * load p (counts p n) i = (n : ℝ) := by
  calc
    _ = ∑ i, (counts p n i : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp [load]
      field_simp [ne_of_gt (positive hp i)]
    _ = n := by exact_mod_cast counts_sum p n

set_option maxHeartbeats 1000000 in
lemma load_bounds {p : Fin 3 → ℝ} (hp : ∀ i, (1/9 : ℝ) ≤ p i)
    (hs : ∑ i, p i = 1) (n : ℕ) (i : Fin 3) :
    (n : ℝ)-9 ≤ load p (counts p n) i ∧
      load p (counts p n) i ≤ (n : ℝ)+9 := by
  have upper := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => mul_le_mul_of_nonneg_left (load_spread hp n i j) (positive hp j).le)
  have lower := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => mul_le_mul_of_nonneg_left (load_spread hp n j i) (positive hp j).le)
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hs,one_mul,
    weighted_load_sum hp n] at upper lower
  constructor <;> linarith

set_option maxHeartbeats 1000000 in
lemma prefix_error {p : Fin 3 → ℝ} (hp : ∀ i, (1/9 : ℝ) ≤ p i)
    (hs : ∑ i, p i = 1) (n : ℕ) (i : Fin 3) :
    |(counts p n i : ℝ) - (n : ℝ)*p i| ≤ 9 := by
  have hpi : p i ≤ 1 := by
    have hh := Finset.single_le_sum (s := Finset.univ)
      (f := p) (fun j _ => (positive hp j).le) (Finset.mem_univ i)
    simpa only [hs] using hh
  have hbounds := load_bounds hp hs n i
  have hu := mul_le_mul_of_nonneg_left hbounds.2 (positive hp i).le
  have hl := mul_le_mul_of_nonneg_left hbounds.1 (positive hp i).le
  have he : p i * load p (counts p n) i = (counts p n i : ℝ) := by
    dsimp [load]
    field_simp [ne_of_gt (positive hp i)]
  rw [he] at hu hl
  apply abs_le.mpr
  constructor <;> nlinarith

noncomputable def segmentCount (p : Fin 3 → ℝ) (a N : ℕ) (i : Fin 3) : ℕ :=
  ∑ j ∈ Finset.range N, if word p (a+j) = i then 1 else 0

set_option maxHeartbeats 1000000 in
lemma counts_succ_word (p : Fin 3 → ℝ) (n : ℕ) (i : Fin 3) :
    counts p (n+1) i = counts p n i + if word p n = i then 1 else 0 := by
  simp only [counts,word,eq_comm]

set_option maxHeartbeats 1000000 in
lemma segmentCount_succ (p : Fin 3 → ℝ) (a N : ℕ) (i : Fin 3) :
    segmentCount p a (N+1) i = segmentCount p a N i +
      if word p (a+N) = i then 1 else 0 := by
  unfold segmentCount
  rw [Finset.sum_range_succ]

set_option maxHeartbeats 1000000 in
lemma counts_add (p : Fin 3 → ℝ) (a N : ℕ) (i : Fin 3) :
    counts p (a+N) i = counts p a i + segmentCount p a N i := by
  induction N with
  | zero => simp [segmentCount]
  | succ N ih =>
    rw [Nat.add_succ,counts_succ_word,ih,segmentCount_succ]
    omega

set_option maxHeartbeats 1000000 in
lemma segment_error {p : Fin 3 → ℝ} (hp : ∀ i, (1/9 : ℝ) ≤ p i)
    (hs : ∑ i, p i = 1) (a N : ℕ) (i : Fin 3) :
    |(segmentCount p a N i : ℝ) - (N : ℝ)*p i| ≤ 18 := by
  have ha := abs_le.mp (prefix_error hp hs a i)
  have hb := abs_le.mp (prefix_error hp hs (a+N) i)
  have hcount := counts_add p a N i
  have hc : (counts p (a+N) i : ℝ) =
      (counts p a i : ℝ)+(segmentCount p a N i : ℝ) := by exact_mod_cast hcount
  push_cast at hb
  apply abs_le.mpr
  constructor <;> linarith

noncomputable def probabilities (t : ℝ) : Fin 3 → ℝ := ![1-t,t-t^2,t^2]

set_option maxHeartbeats 1000000 in
lemma probabilities_sum (t : ℝ) : ∑ i, probabilities t i = 1 := by
  simp [probabilities, Fin.sum_univ_succ]

set_option maxHeartbeats 1000000 in
lemma probabilities_lower {t : ℝ} (ht : t ∈ Set.Icc (1/3 : ℝ) (2/3)) :
    ∀ i, (1/9 : ℝ) ≤ probabilities t i := by
  have hm : (1/3 : ℝ)*(1/3) ≤ t*(1-t) :=
    mul_le_mul ht.1 (by linarith [ht.2]) (by norm_num) (by linarith [ht.1])
  intro i
  fin_cases i
  · change (1/9 : ℝ) ≤ 1-t
    linarith [ht.2]
  · change (1/9 : ℝ) ≤ t-t^2
    nlinarith [hm]
  · change (1/9 : ℝ) ≤ t^2
    nlinarith [ht.1,sq_nonneg (t-1/3)]

end PatternBalanced


/- Own interval-selection ingredient for arxiv-2010.06273, not a root proof. -/
namespace PatternSelection

def isOpen (F : ℕ → Bool) (N : ℕ) : Prop := 0 < N ∧ F (N-1) = true
instance (F : ℕ → Bool) (N : ℕ) : Decidable (isOpen F N) := inferInstanceAs (Decidable (_ ∧ _))

def runs (F : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | N+1 => runs F N + if F N = true ∧ ¬ isOpen F N then 1 else 0

def error (F : ℕ → Bool) (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | N+1 => error F f N + if F N = true then f (N+1)-f N else 0

set_option maxHeartbeats 1000000 in
@[simp] lemma open_succ (F : ℕ → Bool) (N : ℕ) :
    isOpen F (N+1) ↔ F N = true := by simp [isOpen]

set_option maxHeartbeats 1000000 in
lemma error_invariant (F : ℕ → Bool) (f : ℕ → ℝ)
    (hf : ∀ N, |f N| ≤ 9) (N : ℕ) :
    (isOpen F N → |error F f N - f N| ≤ 18*(runs F N : ℝ)-9) ∧
    (¬ isOpen F N → |error F f N| ≤ 18*(runs F N : ℝ)) := by
  induction N with
  | zero => simp [isOpen,error,runs]
  | succ N ih =>
    have hfN := abs_le.mp (hf N)
    by_cases hsel : F N = true
    · have hopen : isOpen F (N+1) := (open_succ F N).mpr hsel
      refine ⟨?_,fun hn => False.elim (hn hopen)⟩
      intro _
      by_cases hprev : isOpen F N
      · have hh := abs_le.mp (ih.1 hprev)
        simp [error,runs,hsel,hprev]
        apply abs_le.mpr
        constructor <;> linarith
      · have hh := abs_le.mp (ih.2 hprev)
        simp [error,runs,hsel,hprev]
        apply abs_le.mpr
        constructor <;> linarith
    · have hopen : ¬ isOpen F (N+1) := by simpa only [open_succ] using hsel
      refine ⟨fun hn => False.elim (hopen hn),?_⟩
      intro _
      by_cases hprev : isOpen F N
      · have hh := abs_le.mp (ih.1 hprev)
        simp [error,runs,hsel,hprev]
        apply abs_le.mpr
        constructor <;> linarith
      · have hh := ih.2 hprev
        simpa [error,runs,hsel,hprev] using hh

set_option maxHeartbeats 1000000 in
theorem selected_error (F : ℕ → Bool) (f : ℕ → ℝ)
    (hf : ∀ N, |f N| ≤ 9) (N : ℕ) :
    |error F f N| ≤ 18*(runs F N : ℝ) := by
  have h := error_invariant F f hf N
  by_cases hopen : isOpen F N
  · have hh := abs_le.mp (h.1 hopen)
    have hb := abs_le.mp (hf N)
    apply abs_le.mpr
    constructor <;> linarith
  · exact h.2 hopen

end PatternSelection

namespace PatternSelection
open scoped BigOperators

set_option maxHeartbeats 1000000 in
lemma runs_eq_sum (F : ℕ → Bool) (N : ℕ) :
    runs F N = ∑ j ∈ Finset.range N, if F j = true ∧ ¬ isOpen F j then 1 else 0 := by
  induction N with
  | zero => simp [runs]
  | succ N ih => simp only [runs,Finset.sum_range_succ,ih]

set_option maxHeartbeats 1000000 in
lemma runs_eq_card (F : ℕ → Bool) (N : ℕ) :
    runs F N = ((Finset.range N).filter (fun j => F j = true ∧ ¬ isOpen F j)).card := by
  rw [runs_eq_sum]
  simp

noncomputable def selectedCount (F : ℕ → Bool) (p : Fin 3 → ℝ) (i : Fin 3) (N : ℕ) : ℕ :=
  ∑ j ∈ Finset.range N, if F j = true ∧ PatternBalanced.word p j = i then 1 else 0

def selectedLength (F : ℕ → Bool) (N : ℕ) : ℕ :=
  ∑ j ∈ Finset.range N, if F j = true then 1 else 0

set_option maxHeartbeats 1000000 in
lemma selectedCount_succ (F : ℕ → Bool) (p : Fin 3 → ℝ) (i : Fin 3) (N : ℕ) :
    selectedCount F p i (N+1) = selectedCount F p i N +
      if F N = true ∧ PatternBalanced.word p N = i then 1 else 0 := by
  unfold selectedCount
  rw [Finset.sum_range_succ]

set_option maxHeartbeats 1000000 in
lemma selectedLength_succ (F : ℕ → Bool) (N : ℕ) :
    selectedLength F (N+1) = selectedLength F N + if F N = true then 1 else 0 := by
  unfold selectedLength
  rw [Finset.sum_range_succ]

set_option maxHeartbeats 1000000 in
lemma error_eq (F : ℕ → Bool) (p : Fin 3 → ℝ) (i : Fin 3) (N : ℕ) :
    error F (fun j => (PatternBalanced.counts p j i : ℝ) - (j : ℝ)*p i) N =
      (selectedCount F p i N : ℝ) - (selectedLength F N : ℝ)*p i := by
  induction N with
  | zero => simp [error,selectedCount,selectedLength]
  | succ N ih =>
    rw [error,ih,selectedCount_succ,selectedLength_succ,PatternBalanced.counts_succ_word]
    by_cases hF : F N = true <;> by_cases hW : PatternBalanced.word p N = i <;>
      simp [hF,hW] <;> ring

set_option maxHeartbeats 1000000 in
theorem selected_word_error (F : ℕ → Bool) {p : Fin 3 → ℝ}
    (hp : ∀ i, (1/9 : ℝ) ≤ p i) (hs : ∑ i, p i = 1) (i : Fin 3) (N : ℕ) :
    |(selectedCount F p i N : ℝ) - (selectedLength F N : ℝ)*p i| ≤
      18*(runs F N : ℝ) := by
  rw [← error_eq]
  exact selected_error F _ (fun j => PatternBalanced.prefix_error hp hs j i) N

end PatternSelection

namespace PatternPath

set_option maxHeartbeats 1000000 in
lemma oscillation_endpoint_degree_le {r : ℕ} (j : Fin (2*r)) (hj : j.val = 0) :
    (neighbors (oscillation r) (firstSwap r j)).card ≤ 1 := by
  have hc := congrArg Finset.card (neighbors_path_image r j)
  rw [Finset.card_image_of_injective _ (firstSwap r).injective] at hc
  rw [hc]
  apply Finset.card_le_one.mpr
  intro u hu v hv
  have hu' := (Finset.mem_filter.mp hu).2
  have hv' := (Finset.mem_filter.mp hv).2
  apply Fin.ext
  omega

def prevIndex {r : ℕ} (j : Fin (2*r)) : Fin (2*r) :=
  ⟨j.val-1,by have hj := j.isLt; omega⟩

def FullFiber {r : ℕ} (S : Finset (Fin ((2*r)*10))) (i : Fin (2*r)) : Prop :=
  ∀ a : Fin 10, pack (i,a) ∈ S

set_option maxHeartbeats 1000000 in
lemma degree22_forces_prev_full {r : ℕ} (w : Fin (2*r) → Fin 3)
    (S : Finset (Fin ((2*r)*10))) (j : Fin (2*r)) (a : Fin 10)
    (hm : (retainedNeighbors (inflate (oscillation r) (fun k => letter (w k))) S
      (pack (firstSwap r j,a))).card = 22) :
    0 < j.val ∧ FullFiber S (firstSwap r (prevIndex j)) := by
  let p := inflate (oscillation r) (fun k => letter (w k))
  have hsource := retained_degree_le p S (pack (firstSwap r j,a))
  have hsource' : 22 ≤ 10*(neighbors (oscillation r) (firstSwap r j)).card+2 := by
    dsimp [p] at hsource
    simpa only [hm,inflate_degree,letter_regular] using hsource
  have hjpos : 0 < j.val := by
    by_contra hh
    have hj0 : j.val = 0 := by omega
    have hc := oscillation_endpoint_degree_le j hj0
    omega
  refine ⟨hjpos,?_⟩
  have hmax : (neighbors p (pack (firstSwap r j,a))).card ≤ 22 :=
    inflated_letters_degree w _ _
  have hsub := maximal_full_neighbors p S (pack (firstSwap r j,a)) hmax hm
  have he : InvAdj (oscillation r) (firstSwap r j) (firstSwap r (prevIndex j)) := by
    apply (oscillation_path r j (prevIndex j)).mpr
    right
    change j.val-1+1=j.val
    omega
  intro b
  apply hsub
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _,(inflate_adj _ _ _ _ _ _).mpr (Or.inl he)⟩

noncomputable def runStarts {r : ℕ} (S : Finset (Fin ((2*r)*10))) : Finset (Fin (2*r)) := by
  classical
  exact Finset.univ.filter (fun j => FullFiber S (firstSwap r j) ∧
    ¬ (0 < j.val ∧ FullFiber S (firstSwap r (prevIndex j))))

def pathPack (r : ℕ) : Fin (2*r) × Fin 10 ≃ Fin ((2*r)*10) :=
  (Equiv.prodCongr (firstSwap r) (Equiv.refl (Fin 10))).trans pack

set_option maxHeartbeats 1000000 in
@[simp] lemma pathPack_apply {r : ℕ} (j : Fin (2*r)) (a : Fin 10) :
    pathPack r (j,a) = pack (firstSwap r j,a) := rfl

noncomputable def defective {r : ℕ} (w : Fin (2*r) → Fin 3)
    (S : Finset (Fin ((2*r)*10))) : Finset (Fin ((2*r)*10)) := by
  classical
  exact S.filter (fun u => (retainedNeighbors
    (inflate (oscillation r) (fun k => letter (w k))) S u).card < 22)

set_option maxHeartbeats 1000000 in
lemma starts_defective {r : ℕ} (w : Fin (2*r) → Fin 3)
    (S : Finset (Fin ((2*r)*10))) :
    ((runStarts S).product (Finset.univ : Finset (Fin 10))).image (pathPack r) ⊆
      defective w S := by
  classical
  intro v hv
  obtain ⟨⟨j,a⟩,hja,rfl⟩ := Finset.mem_image.mp hv
  have hj := (Finset.mem_product.mp hja).1
  have hs := (Finset.mem_filter.mp hj).2
  have hin : pack (firstSwap r j,a) ∈ S := hs.1 a
  have hle := inflated_letters_degree w (firstSwap r j) a
  have hret := retained_degree_le
    (inflate (oscillation r) (fun k => letter (w k))) S (pack (firstSwap r j,a))
  have hne : (retainedNeighbors (inflate (oscillation r) (fun k => letter (w k))) S
      (pack (firstSwap r j,a))).card ≠ 22 := by
    intro hh
    exact hs.2 (degree22_forces_prev_full w S j a hh)
  change pack (firstSwap r j,a) ∈ defective w S
  apply Finset.mem_filter.mpr
  exact ⟨hin,by omega⟩

set_option maxHeartbeats 1000000 in
lemma run_charge {r : ℕ} (w : Fin (2*r) → Fin 3)
    (S : Finset (Fin ((2*r)*10))) : 10*(runStarts S).card ≤ (defective w S).card := by
  have hc := Finset.card_le_card (starts_defective w S)
  rw [Finset.card_image_of_injective _ (pathPack r).injective] at hc
  simpa [Finset.product_eq_sprod,Finset.card_product,Nat.mul_comm] using hc


end PatternPath

namespace PatternPath
open scoped BigOperators

noncomputable def selectedFull {r : ℕ} (S : Finset (Fin ((2*r)*10))) (n : ℕ) : Bool := by
  classical
  exact decide (∃ hn : n < 2*r, FullFiber S (firstSwap r ⟨n,hn⟩))

set_option maxHeartbeats 1000000 in
lemma selectedFull_fin {r : ℕ} (S : Finset (Fin ((2*r)*10))) (j : Fin (2*r)) :
    selectedFull S j.val = true ↔ FullFiber S (firstSwap r j) := by
  classical
  simp only [selectedFull,decide_eq_true_eq]
  constructor
  · rintro ⟨hj,hfull⟩
    exact hfull
  · intro hfull
    exact ⟨j.isLt,hfull⟩

set_option maxHeartbeats 1000000 in
lemma open_selectedFull {r : ℕ} (S : Finset (Fin ((2*r)*10))) (j : Fin (2*r)) :
    PatternSelection.isOpen (selectedFull S) j.val ↔
      0 < j.val ∧ FullFiber S (firstSwap r (prevIndex j)) := by
  change (0 < j.val ∧ selectedFull S (prevIndex j).val = true) ↔ _
  rw [selectedFull_fin]

set_option maxHeartbeats 1000000 in
lemma starts_image {r : ℕ} (S : Finset (Fin ((2*r)*10))) :
    (runStarts S).image Fin.val = (Finset.range (2*r)).filter
      (fun j => selectedFull S j = true ∧ ¬ PatternSelection.isOpen (selectedFull S) j) := by
  classical
  ext n
  simp only [Finset.mem_image,runStarts,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_range]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨j.isLt,(selectedFull_fin S j).mpr hj.1,
      fun hn => hj.2 ((open_selectedFull S j).mp hn)⟩
  · rintro ⟨hn,hF,hO⟩
    let j : Fin (2*r) := ⟨n,hn⟩
    refine ⟨j,⟨(selectedFull_fin S j).mp hF,?_⟩,rfl⟩
    exact fun hh => hO ((open_selectedFull S j).mpr hh)

set_option maxHeartbeats 1000000 in
lemma run_charge_selected {r : ℕ} (w : Fin (2*r) → Fin 3)
    (S : Finset (Fin ((2*r)*10))) :
    10*PatternSelection.runs (selectedFull S) (2*r) ≤ (defective w S).card := by
  rw [PatternSelection.runs_eq_card,← starts_image,
    Finset.card_image_of_injective _ Fin.val_injective]
  exact run_charge w S

set_option maxHeartbeats 1000000 in
lemma selected_full_word_error {r : ℕ} (w : Fin (2*r) → Fin 3)
    (S : Finset (Fin ((2*r)*10))) {p : Fin 3 → ℝ}
    (hp : ∀ i, (1/9 : ℝ) ≤ p i) (hs : ∑ i, p i = 1) (i : Fin 3) :
    |10*(PatternSelection.selectedCount (selectedFull S) p i (2*r) : ℝ) -
      (10*(PatternSelection.selectedLength (selectedFull S) (2*r) : ℝ))*p i| ≤
      18*((defective w S).card : ℝ) := by
  have h := abs_le.mp (PatternSelection.selected_word_error (selectedFull S) hp hs i (2*r))
  have hc : 10*(PatternSelection.runs (selectedFull S) (2*r) : ℝ) ≤
      ((defective w S).card : ℝ) := by exact_mod_cast run_charge_selected w S
  apply abs_le.mpr
  constructor <;> linarith

end PatternPath

namespace PatternPath
open scoped BigOperators

noncomputable def fullBlocks {r : ℕ} (S : Finset (Fin ((2*r)*10))) : Finset (Fin (2*r)) := by
  classical
  exact Finset.univ.filter (fun j => FullFiber S (firstSwap r j))

noncomputable def letterBlocks {r : ℕ} (S : Finset (Fin ((2*r)*10)))
    (p : Fin 3 → ℝ) (c : Fin 3) : Finset (Fin (2*r)) := by
  classical
  exact (fullBlocks S).filter (fun j => PatternBalanced.word p j.val = c)

noncomputable def fullVertices {r : ℕ} (S : Finset (Fin ((2*r)*10))) :
    Finset (Fin ((2*r)*10)) :=
  ((fullBlocks S).product (Finset.univ : Finset (Fin 10))).image (pathPack r)

noncomputable def fullLetterVertices {r : ℕ} (S : Finset (Fin ((2*r)*10)))
    (p : Fin 3 → ℝ) (c : Fin 3) : Finset (Fin ((2*r)*10)) :=
  ((letterBlocks S p c).product (Finset.univ : Finset (Fin 10))).image (pathPack r)

set_option maxHeartbeats 1000000 in
lemma fullBlocks_image {r : ℕ} (S : Finset (Fin ((2*r)*10))) :
    (fullBlocks S).image Fin.val = (Finset.range (2*r)).filter (fun j => selectedFull S j = true) := by
  classical
  ext n
  simp only [Finset.mem_image,fullBlocks,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_range]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨j.isLt,(selectedFull_fin S j).mpr hj⟩
  · rintro ⟨hn,hF⟩
    exact ⟨⟨n,hn⟩,(selectedFull_fin S ⟨n,hn⟩).mp hF,rfl⟩

set_option maxHeartbeats 1000000 in
lemma letterBlocks_image {r : ℕ} (S : Finset (Fin ((2*r)*10))) (p : Fin 3 → ℝ) (c : Fin 3) :
    (letterBlocks S p c).image Fin.val = (Finset.range (2*r)).filter
      (fun j => selectedFull S j = true ∧ PatternBalanced.word p j = c) := by
  classical
  ext n
  simp only [Finset.mem_image,letterBlocks,fullBlocks,Finset.mem_filter,Finset.mem_univ,
    true_and,Finset.mem_range]
  constructor
  · rintro ⟨j,⟨hj,hc⟩,rfl⟩
    exact ⟨j.isLt,(selectedFull_fin S j).mpr hj,hc⟩
  · rintro ⟨hn,hF,hc⟩
    exact ⟨⟨n,hn⟩,⟨(selectedFull_fin S ⟨n,hn⟩).mp hF,hc⟩,rfl⟩

set_option maxHeartbeats 1000000 in
lemma fullVertices_card {r : ℕ} (S : Finset (Fin ((2*r)*10))) :
    (fullVertices S).card = 10*PatternSelection.selectedLength (selectedFull S) (2*r) := by
  classical
  rw [fullVertices,Finset.card_image_of_injective _ (pathPack r).injective]
  have hc := congrArg Finset.card (fullBlocks_image S)
  rw [Finset.card_image_of_injective _ Fin.val_injective] at hc
  simp only [Finset.product_eq_sprod,Finset.card_product,Finset.card_univ,Fintype.card_fin]
  rw [hc]
  simp [PatternSelection.selectedLength,Nat.mul_comm]

set_option maxHeartbeats 1000000 in
lemma fullLetterVertices_card {r : ℕ} (S : Finset (Fin ((2*r)*10))) (p : Fin 3 → ℝ) (c : Fin 3) :
    (fullLetterVertices S p c).card =
      10*PatternSelection.selectedCount (selectedFull S) p c (2*r) := by
  classical
  rw [fullLetterVertices,Finset.card_image_of_injective _ (pathPack r).injective]
  have hc := congrArg Finset.card (letterBlocks_image S p c)
  rw [Finset.card_image_of_injective _ Fin.val_injective] at hc
  simp only [Finset.product_eq_sprod,Finset.card_product,Finset.card_univ,Fintype.card_fin]
  rw [hc]
  simp [PatternSelection.selectedCount,Nat.mul_comm]

set_option maxHeartbeats 1000000 in
lemma fullVertices_mem {r : ℕ} (S : Finset (Fin ((2*r)*10))) (j : Fin (2*r)) (a : Fin 10) :
    pathPack r (j,a) ∈ fullVertices S ↔ FullFiber S (firstSwap r j) := by
  classical
  constructor
  · intro hv
    obtain ⟨⟨k,b⟩,hk,he⟩ := Finset.mem_image.mp hv
    cases (pathPack r).injective he
    exact (Finset.mem_filter.mp (Finset.mem_product.mp hk).1).2
  · intro hj
    exact Finset.mem_image.mpr ⟨(j,a),Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,Finset.mem_univ _⟩,rfl⟩

set_option maxHeartbeats 1000000 in
lemma fullLetterVertices_mem {r : ℕ} (S : Finset (Fin ((2*r)*10)))
    (p : Fin 3 → ℝ) (c : Fin 3) (j : Fin (2*r)) (a : Fin 10) :
    pathPack r (j,a) ∈ fullLetterVertices S p c ↔
      FullFiber S (firstSwap r j) ∧ PatternBalanced.word p j.val = c := by
  classical
  constructor
  · intro hv
    obtain ⟨⟨k,b⟩,hk,he⟩ := Finset.mem_image.mp hv
    cases (pathPack r).injective he
    have hh := Finset.mem_filter.mp (Finset.mem_product.mp hk).1
    exact ⟨(Finset.mem_filter.mp hh.1).2,hh.2⟩
  · intro hj
    exact Finset.mem_image.mpr ⟨(j,a),Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj.1⟩,hj.2⟩,
        Finset.mem_univ _⟩,rfl⟩

set_option maxHeartbeats 1000000 in
lemma fullVertices_subset {r : ℕ} (S : Finset (Fin ((2*r)*10))) : fullVertices S ⊆ S := by
  intro v hv
  obtain ⟨⟨j,a⟩,rfl⟩ := (pathPack r).surjective v
  exact (fullVertices_mem S j a).mp hv a

set_option maxHeartbeats 1000000 in
lemma fullLetterVertices_subset {r : ℕ} (S : Finset (Fin ((2*r)*10)))
    (p : Fin 3 → ℝ) (c : Fin 3) : fullLetterVertices S p c ⊆ fullVertices S := by
  intro v hv
  obtain ⟨⟨j,a⟩,rfl⟩ := (pathPack r).surjective v
  exact (fullVertices_mem S j a).mpr ((fullLetterVertices_mem S p c j a).mp hv).1

end PatternPath

namespace PatternPath
open scoped BigOperators

noncomputable def physicalWord (p : Fin 3 → ℝ) (r : ℕ) (i : Fin (2*r)) : Fin 3 :=
  PatternBalanced.word p (firstSwap r i).val

noncomputable def wordHost (p : Fin 3 → ℝ) (r : ℕ) : Perm ((2*r)*10) :=
  inflate (oscillation r) (fun i => letter (physicalWord p r i))

noncomputable def sourceLabel (p : Fin 3 → ℝ) (r : ℕ) (v : Fin ((2*r)*10)) : Fin 3 :=
  PatternBalanced.word p (((pathPack r).symm v).1).val

set_option maxHeartbeats 1000000 in
@[simp] lemma sourceLabel_pathPack (p : Fin 3 → ℝ) (r : ℕ) (j : Fin (2*r)) (a : Fin 10) :
    sourceLabel p r (pathPack r (j,a)) = PatternBalanced.word p j.val := by
  simp only [sourceLabel,Equiv.symm_apply_apply]

noncomputable def goodLetterVertices {r : ℕ} (S : Finset (Fin ((2*r)*10)))
    (p : Fin 3 → ℝ) (c : Fin 3) : Finset (Fin ((2*r)*10)) := by
  classical
  exact S.filter (fun v => Good (wordHost p r) S v ∧ sourceLabel p r v = c)

set_option maxHeartbeats 1000000 in
lemma goodLetters_subset_full {r : ℕ} (S : Finset (Fin ((2*r)*10)))
    (p : Fin 3 → ℝ) (c : Fin 3) : goodLetterVertices S p c ⊆ fullLetterVertices S p c := by
  classical
  intro v hv
  obtain ⟨⟨j,a⟩,rfl⟩ := (pathPack r).surjective v
  have hh := (Finset.mem_filter.mp hv).2
  apply (fullLetterVertices_mem S p c j a).mpr
  refine ⟨?_,by simpa only [sourceLabel_pathPack] using hh.2⟩
  exact good_fiber_full (physicalWord p r) S (firstSwap r j) a hh.1

set_option maxHeartbeats 1000000 in
lemma fullLetters_cover {r : ℕ} (S : Finset (Fin ((2*r)*10)))
    (p : Fin 3 → ℝ) (c : Fin 3) :
    fullLetterVertices S p c ⊆ goodLetterVertices S p c ∪ nonGood (wordHost p r) S := by
  classical
  intro v hv
  have hvs := fullVertices_subset S (fullLetterVertices_subset S p c hv)
  obtain ⟨⟨j,a⟩,rfl⟩ := (pathPack r).surjective v
  have hc := ((fullLetterVertices_mem S p c j a).mp hv).2
  by_cases hg : Good (wordHost p r) S (pathPack r (j,a))
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨hvs,hg,by simpa only [sourceLabel_pathPack] using hc⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvs,hg⟩)

set_option maxHeartbeats 1000000 in
lemma wordHost_max {r : ℕ} (p : Fin 3 → ℝ) (S : Finset (Fin ((2*r)*10))) :
    ∀ v, (retainedNeighbors (wordHost p r) S v).card ≤ 22 := by
  intro v
  obtain ⟨⟨i,a⟩,rfl⟩ := pack.surjective v
  exact (retained_degree_le _ _ _).trans (inflated_letters_degree (physicalWord p r) i a)

set_option maxHeartbeats 1000000 in
lemma good_letter_bounds {r : ℕ} (S : Finset (Fin ((2*r)*10)))
    (p : Fin 3 → ℝ) (c : Fin 3) :
    (goodLetterVertices S p c).card ≤
        10*PatternSelection.selectedCount (selectedFull S) p c (2*r) ∧
    10*PatternSelection.selectedCount (selectedFull S) p c (2*r) ≤
        (goodLetterVertices S p c).card + 23*(defective (physicalWord p r) S).card := by
  have hu := Finset.card_le_card (goodLetters_subset_full S p c)
  rw [fullLetterVertices_card] at hu
  refine ⟨hu,?_⟩
  have hl := Finset.card_le_card (fullLetters_cover S p c)
  have hc := Finset.card_union_le (goodLetterVertices S p c) (nonGood (wordHost p r) S)
  have hn := nonGood_bound (wordHost p r) S (wordHost_max p S)
  change (nonGood (wordHost p r) S).card ≤ 23*(defective (physicalWord p r) S).card at hn
  rw [fullLetterVertices_card] at hl
  omega

set_option maxHeartbeats 1000000 in
lemma full_length_le {r : ℕ} (S : Finset (Fin ((2*r)*10))) :
    10*PatternSelection.selectedLength (selectedFull S) (2*r) ≤ S.card := by
  have h := Finset.card_le_card (fullVertices_subset S)
  simpa only [fullVertices_card] using h

set_option maxHeartbeats 1000000 in
lemma tangent_budget_algebra {X Y W N b t tau : ℝ}
    (hb : 0 ≤ b) (hW : 0 ≤ W) (hWN : W ≤ N) (htau : tau ∈ Set.Icc (0 : ℝ) 1)
    (hX : X ≤ W*t+36*b) (hY : W*t^2-41*b ≤ Y) :
    -123*b ≤ Y-2*tau*X+tau^2*N := by
  have hx := mul_le_mul_of_nonneg_left hX (by nlinarith [htau.1] : 0 ≤ 2*tau)
  have hn := mul_le_mul_of_nonneg_left hWN (sq_nonneg tau)
  have htb := mul_le_mul_of_nonneg_right htau.2 hb
  have hs := mul_nonneg hW (sq_nonneg (t-tau))
  nlinarith

set_option maxHeartbeats 1000000 in
theorem leaf_tangent_budget {r : ℕ} (t : ℝ)
    (ht : t ∈ Set.Icc (1/3 : ℝ) (2/3)) (S : Finset (Fin ((2*r)*10)))
    (tau : ℝ) (htau : tau ∈ Set.Icc (0 : ℝ) 1) :
    -123*((badVertices (wordHost (PatternBalanced.probabilities t) r) S).card : ℝ) ≤
      ((goodLetterVertices S (PatternBalanced.probabilities t) 2).card : ℝ) -
      2*tau*(((goodLetterVertices S (PatternBalanced.probabilities t) 1).card +
        (goodLetterVertices S (PatternBalanced.probabilities t) 2).card : ℕ) : ℝ) +
      tau^2*(S.card : ℝ) := by
  let p := PatternBalanced.probabilities t
  let b : ℝ := (badVertices (wordHost p r) S).card
  let W : ℝ := 10*(PatternSelection.selectedLength (selectedFull S) (2*r) : ℝ)
  let X : ℝ := ((goodLetterVertices S p 1).card + (goodLetterVertices S p 2).card : ℕ)
  let Y : ℝ := (goodLetterVertices S p 2).card
  have hp : ∀ i, (1/9 : ℝ) ≤ p i := PatternBalanced.probabilities_lower ht
  have hs : ∑ i, p i = 1 := PatternBalanced.probabilities_sum t
  have h1 := abs_le.mp (selected_full_word_error (physicalWord p r) S hp hs 1)
  have h2 := abs_le.mp (selected_full_word_error (physicalWord p r) S hp hs 2)
  change -(18*b) ≤ 10*(PatternSelection.selectedCount (selectedFull S) p 1 (2*r) : ℝ) - W*(t-t^2) ∧
    10*(PatternSelection.selectedCount (selectedFull S) p 1 (2*r) : ℝ) - W*(t-t^2) ≤ 18*b at h1
  change -(18*b) ≤ 10*(PatternSelection.selectedCount (selectedFull S) p 2 (2*r) : ℝ) - W*t^2 ∧
    10*(PatternSelection.selectedCount (selectedFull S) p 2 (2*r) : ℝ) - W*t^2 ≤ 18*b at h2
  have hu1 : ((goodLetterVertices S p 1).card : ℝ) ≤
      10*(PatternSelection.selectedCount (selectedFull S) p 1 (2*r) : ℝ) := by
    exact_mod_cast (good_letter_bounds S p 1).1
  have hu2 : ((goodLetterVertices S p 2).card : ℝ) ≤
      10*(PatternSelection.selectedCount (selectedFull S) p 2 (2*r) : ℝ) := by
    exact_mod_cast (good_letter_bounds S p 2).1
  have hl2 : 10*(PatternSelection.selectedCount (selectedFull S) p 2 (2*r) : ℝ) ≤ Y+23*b := by
    change 10*(PatternSelection.selectedCount (selectedFull S) p 2 (2*r) : ℝ) ≤
      ((goodLetterVertices S p 2).card : ℝ)+23*((defective (physicalWord p r) S).card : ℝ)
    exact_mod_cast (good_letter_bounds S p 2).2
  have hX : X ≤ W*t+36*b := by
    dsimp [X]
    push_cast
    nlinarith [h1.2,h2.2]
  have hY : W*t^2-41*b ≤ Y := by linarith [h2.1]
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hW : 0 ≤ W := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  have hWN : W ≤ (S.card : ℝ) := by
    dsimp [W]
    exact_mod_cast full_length_le S
  exact tangent_budget_algebra hb hW hWN htau hX hY

end PatternPath

namespace PatternComponents
open PatternCore PatternPath
open scoped BigOperators

def leftEmbedding (m n : ℕ) : Fin m ↪o Fin (m+n) :=
  OrderEmbedding.ofStrictMono (Fin.castAdd n) (by intro i j h; exact h)
def rightEmbedding (m n : ℕ) : Fin n ↪o Fin (m+n) :=
  OrderEmbedding.ofStrictMono (Fin.natAdd m) (by
    intro i j h
    change m+i.val < m+j.val
    exact Nat.add_lt_add_left h m)

set_option maxHeartbeats 1000000 in
@[simp] lemma leftEmbedding_apply (m n : ℕ) (i : Fin m) :
    leftEmbedding m n i = Fin.castAdd n i := rfl
set_option maxHeartbeats 1000000 in
@[simp] lemma rightEmbedding_apply (m n : ℕ) (i : Fin n) :
    rightEmbedding m n i = Fin.natAdd m i := rfl

set_option maxHeartbeats 1000000 in
lemma adj_left {m n : ℕ} (p : PatternCore.Perm m) (q : PatternCore.Perm n) (i j : Fin m) :
    InvAdj (directSum p q) (Fin.castAdd n i) (Fin.castAdd n j) ↔ InvAdj p i j := by
  simp only [InvAdj,directSum_left,Fin.lt_def,Fin.val_castAdd]

set_option maxHeartbeats 1000000 in
lemma adj_right {m n : ℕ} (p : PatternCore.Perm m) (q : PatternCore.Perm n) (i j : Fin n) :
    InvAdj (directSum p q) (Fin.natAdd m i) (Fin.natAdd m j) ↔ InvAdj q i j := by
  simp only [InvAdj,directSum_right,Fin.lt_def,Fin.val_natAdd,Nat.add_lt_add_iff_left]

set_option maxHeartbeats 1000000 in
lemma adj_cross {m n : ℕ} (p : PatternCore.Perm m) (q : PatternCore.Perm n) (i : Fin m) (j : Fin n) :
    ¬ InvAdj (directSum p q) (Fin.castAdd n i) (Fin.natAdd m j) := by
  simp only [InvAdj,directSum_left,directSum_right,Fin.lt_def,Fin.val_castAdd,Fin.val_natAdd]
  have hi := i.isLt
  have hp := (p i).isLt
  omega

set_option maxHeartbeats 1000000 in
lemma sumNeighbors_left {m n : ℕ} (p : PatternCore.Perm m) (q : PatternCore.Perm n) (i : Fin m) :
    neighbors (directSum p q) (leftEmbedding m n i) = (neighbors p i).image (leftEmbedding m n) := by
  classical
  ext v
  constructor
  · intro hv
    obtain ⟨v,rfl⟩ := finSumFinEquiv.surjective v
    cases v with
    | inl j =>
      refine Finset.mem_image.mpr ⟨j,?_,rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (adj_left p q i j).mp (Finset.mem_filter.mp hv).2⟩
    | inr j => exact False.elim (adj_cross p q i j (Finset.mem_filter.mp hv).2)
  · rintro hv
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (adj_left p q i j).mpr (Finset.mem_filter.mp hj).2⟩

set_option maxHeartbeats 1000000 in
lemma sumNeighbors_right {m n : ℕ} (p : PatternCore.Perm m) (q : PatternCore.Perm n) (i : Fin n) :
    neighbors (directSum p q) (rightEmbedding m n i) = (neighbors q i).image (rightEmbedding m n) := by
  classical
  ext v
  constructor
  · intro hv
    obtain ⟨v,rfl⟩ := finSumFinEquiv.surjective v
    cases v with
    | inl j => exact False.elim (adj_cross p q j i (invAdj_symm.mp (Finset.mem_filter.mp hv).2))
    | inr j =>
      refine Finset.mem_image.mpr ⟨j,?_,rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (adj_right p q i j).mp (Finset.mem_filter.mp hv).2⟩
  · rintro hv
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (adj_right p q i j).mpr (Finset.mem_filter.mp hj).2⟩

noncomputable def mask {m n : ℕ} (e : Fin m ↪o Fin n) (S : Finset (Fin n)) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun i => e i ∈ S)

set_option maxHeartbeats 1000000 in
lemma component_retained {m n : ℕ} (p : PatternCore.Perm m) (host : PatternCore.Perm n)
    (e : Fin m ↪o Fin n) (hn : ∀ u, neighbors host (e u) = (neighbors p u).image e)
    (S : Finset (Fin n)) (u : Fin m) :
    retainedNeighbors host S (e u) = (retainedNeighbors p (mask e S) u).image e := by
  classical
  ext v
  constructor
  · intro hv
    have hvn := (Finset.mem_inter.mp hv).1
    rw [hn u] at hvn
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hvn
    refine Finset.mem_image.mpr ⟨j,Finset.mem_inter.mpr ⟨hj,?_⟩,rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_inter.mp hv).2⟩
  · intro hv
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
    refine Finset.mem_inter.mpr ⟨?_,(Finset.mem_filter.mp (Finset.mem_inter.mp hj).2).2⟩
    rw [hn u]
    exact Finset.mem_image.mpr ⟨j,(Finset.mem_inter.mp hj).1,rfl⟩

set_option maxHeartbeats 1000000 in
lemma component_degree {m n : ℕ} (p : PatternCore.Perm m) (host : PatternCore.Perm n)
    (e : Fin m ↪o Fin n) (hn : ∀ u, neighbors host (e u) = (neighbors p u).image e)
    (S : Finset (Fin n)) (u : Fin m) :
    (retainedNeighbors host S (e u)).card = (retainedNeighbors p (mask e S) u).card := by
  rw [component_retained p host e hn S u,Finset.card_image_of_injective _ e.injective]

set_option maxHeartbeats 1000000 in
lemma component_good {m n : ℕ} (p : PatternCore.Perm m) (host : PatternCore.Perm n)
    (e : Fin m ↪o Fin n) (hn : ∀ u, neighbors host (e u) = (neighbors p u).image e)
    (S : Finset (Fin n)) (u : Fin m) :
    Good host S (e u) ↔ Good p (mask e S) u := by
  classical
  constructor
  · rintro ⟨hus,hud,huN⟩
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hus⟩,?_,?_⟩
    · simpa only [component_degree p host e hn S u] using hud
    · intro v hv
      have hve : e v ∈ retainedNeighbors host S (e u) := by
        rw [component_retained p host e hn S u]
        exact Finset.mem_image.mpr ⟨v,hv,rfl⟩
      simpa only [component_degree p host e hn S v] using huN (e v) hve
  · rintro ⟨hus,hud,huN⟩
    refine ⟨(Finset.mem_filter.mp hus).2,?_,?_⟩
    · simpa only [component_degree p host e hn S u] using hud
    · intro v hv
      rw [component_retained p host e hn S u] at hv
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
      simpa only [component_degree p host e hn S j] using huN j hj

set_option maxHeartbeats 1000000 in
lemma sum_mask_card {m n : ℕ} (S : Finset (Fin (m+n))) :
    S.card = (mask (leftEmbedding m n) S).card + (mask (rightEmbedding m n) S).card := by
  classical
  have hc : S.card = ∑ i : Fin (m+n), if i ∈ S then 1 else 0 := by simp
  rw [hc,Fin.sum_univ_add]
  simp [mask] <;> rfl

end PatternComponents

namespace PatternCore

open Filter
open scoped Topology BigOperators

set_option maxHeartbeats 1000000 in
lemma observable_bounds {k n : ℕ} (hk : 1 ≤ k) (w : Perm k → ℝ)
    (hw : ∀ pat, w pat ∈ Set.Icc (0 : ℝ) 1) (host : Perm n) :
    observable w (fun pat => frequency pat host) ∈ Set.Icc (0 : ℝ) 1 := by
  rw [observable_frequency]
  have h0 : 0 ≤ ∑ s ∈ Finset.range (n+1-k), w (atPattern host s) :=
    Finset.sum_nonneg (fun s _ => (hw _).1)
  have h1 : (∑ s ∈ Finset.range (n+1-k), w (atPattern host s)) ≤ (n : ℝ) := by
    calc
      _ ≤ ∑ s ∈ Finset.range (n+1-k), (1 : ℝ) :=
        Finset.sum_le_sum (fun s _ => (hw _).2)
      _ = (n+1-k : ℕ) := by simp
      _ ≤ (n : ℝ) := by exact_mod_cast (show n+1-k ≤ n by omega)
  refine ⟨div_nonneg h0 (Nat.cast_nonneg _),?_⟩
  by_cases hn : n = 0
  · simp [hn]
  · exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hn)).mpr h1

set_option maxHeartbeats 1000000 in
lemma observable_tendsto {k : ℕ} {v : Perm k → ℝ} {seq : ℕ → Perm k → ℝ}
    (h : ∀ pat, Tendsto (fun t => seq t pat) atTop (𝓝 (v pat))) (w : Perm k → ℝ) :
    Tendsto (fun t => observable w (seq t)) atTop (𝓝 (observable w v)) := by
  change Tendsto (fun t => ∑ pat, w pat * seq t pat) atTop (𝓝 (∑ pat, w pat * v pat))
  apply tendsto_finset_sum
  intro pat hpat
  exact tendsto_const_nhds.mul (h pat)

def avoids (B : (n : ℕ) → Set (Perm n)) {n : ℕ} (host : Perm n) : Prop :=
  ∀ k, ∀ pattern ∈ B k, ¬ ∃ positions : Fin k ↪o Fin n, SameRel pattern host positions

def feasibleRegion (B : (n : ℕ) → Set (Perm n)) (k : ℕ) : Set (Perm k → ℝ) :=
  {v | (∀ pattern, v pattern ∈ Set.Icc 0 1) ∧
    ∃ (sizes : ℕ → ℕ) (hosts : (t : ℕ) → Perm (sizes t)),
      (∀ t, avoids B (hosts t)) ∧ Tendsto sizes atTop atTop ∧
        ∀ pattern : Perm k,
          Tendsto (fun t => frequency pattern (hosts t)) atTop (𝓝 (v pattern))}

set_option maxHeartbeats 1000000 in
lemma feasible_subsequence {B : (n : ℕ) → Set (Perm n)} {k : ℕ} (hk : 1 ≤ k)
    (sizes : ℕ → ℕ) (hosts : (t : ℕ) → Perm (sizes t))
    (havoid : ∀ t, avoids B (hosts t)) (hsize : Tendsto sizes atTop atTop) :
    ∃ v ∈ feasibleRegion B k, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ pat : Perm k, Tendsto (fun t => frequency pat (hosts (φ t))) atTop (𝓝 (v pat)) := by
  let cube : Set (Perm k → ℝ) := Set.Icc (fun _ => 0) (fun _ => 1)
  have hcompact : IsCompact cube := isCompact_Icc
  have hin : ∀ t, (fun pat : Perm k => frequency pat (hosts t)) ∈ cube := by
    intro t
    exact ⟨fun pat => (frequency_bounds hk pat (hosts t)).1,
      fun pat => (frequency_bounds hk pat (hosts t)).2⟩
  obtain ⟨v,hv,φ,hφ,hlim⟩ := hcompact.tendsto_subseq hin
  have hcoord : ∀ pat : Perm k,
      Tendsto (fun t => frequency pat (hosts (φ t))) atTop (𝓝 (v pat)) :=
    fun pat => (tendsto_pi_nhds.mp hlim) pat
  refine ⟨v,⟨fun pat => ⟨hv.1 pat,hv.2 pat⟩,?_,?_,?_,?_,?_⟩,φ,hφ,hcoord⟩
  · exact sizes ∘ φ
  · exact fun t => hosts (φ t)
  · exact fun t => havoid (φ t)
  · exact hsize.comp hφ.tendsto_atTop
  · exact hcoord


end PatternCore

namespace PatternClass
open PatternCore

noncomputable def generator (t : ℝ) (r : ℕ) : Perm ((2*r)*10) :=
  PatternPath.inflate (PatternPath.oscillation r) (fun i => PatternPath.letter
    (PatternBalanced.word (PatternBalanced.probabilities t) (PatternPath.firstSwap r i).val))

inductive Source : (n : ℕ) → Perm n → Prop
  | generator (t : ℝ) (ht : t ∈ Set.Icc (1/3 : ℝ) (2/3)) (r : ℕ) (hr : 2 ≤ r) :
      Source ((2*r)*10) (generator t r)
  | sum {m n : ℕ} {p : Perm m} {q : Perm n} :
      Source m p → Source n q → Source (m+n) (directSum p q)

def C {n : ℕ} (p : Perm n) : Prop :=
  ∃ m, ∃ host : Perm m, Source m host ∧ IsPattern p host

set_option maxHeartbeats 1000000 in
lemma C_generator (t : ℝ) (ht : t ∈ Set.Icc (1/3 : ℝ) (2/3)) (r : ℕ) (hr : 2 ≤ r) :
    C (generator t r) := ⟨_,_,Source.generator t ht r hr,isPattern_refl _⟩

set_option maxHeartbeats 1000000 in
lemma hereditary {m n : ℕ} {p : Perm m} {q : Perm n} (hp : C p) (hq : IsPattern q p) :
    C q := by
  obtain ⟨l,host,hh,he⟩ := hp
  exact ⟨l,host,hh,isPattern_trans hq he⟩

set_option maxHeartbeats 1000000 in
lemma C_sum {m n : ℕ} {p : Perm m} {q : Perm n} (hp : C p) (hq : C q) :
    C (directSum p q) := by
  obtain ⟨l,P,hP,eP⟩ := hp
  obtain ⟨k,Q,hQ,eQ⟩ := hq
  exact ⟨l+k,directSum P Q,Source.sum hP hQ,isPattern_directSum eP eQ⟩

def forbidden (n : ℕ) : Set (Perm n) := {p | ¬ C p}

def avoids (B : (n : ℕ) → Set (Perm n)) {n : ℕ} (host : Perm n) : Prop :=
  ∀ k, ∀ pattern ∈ B k, ¬ ∃ positions : Fin k ↪o Fin n, SameRel pattern host positions

set_option maxHeartbeats 1000000 in
lemma avoids_iff {n : ℕ} (host : Perm n) : avoids forbidden host ↔ C host := by
  constructor
  · intro h
    by_contra hh
    exact h n host hh (isPattern_refl host)
  · intro h k p hp he
    exact hp (hereditary h he)

set_option maxHeartbeats 1000000 in
lemma sum_closed {m n : ℕ} (p : Perm m) (q : Perm n)
    (hp : avoids forbidden p) (hq : avoids forbidden q) :
    avoids forbidden (directSum p q) :=
  (avoids_iff _).mpr (C_sum ((avoids_iff _).mp hp) ((avoids_iff _).mp hq))

end PatternClass


/- Own convex ingredient for the prospective permutation-class counterexample.
No target proof and no submission. -/
namespace PatternParabola
open Set
abbrev Point := Fin 2 → ℝ

def curve (t : ℝ) : Point := ![t, t^2]
def tangent (t : ℝ) (z : Point) : ℝ := z 1 - 2*t*z 0 + t^2

set_option maxHeartbeats 1000000 in
lemma tangent_nonneg {z : Point} (hz : z 0 ^ 2 ≤ z 1) (t : ℝ) :
    0 ≤ tangent t z := by
  dsimp [tangent]
  nlinarith [sq_nonneg (z 0 - t)]

set_option maxHeartbeats 1000000 in
lemma tangent_zero {z : Point} (hz : z 0 ^ 2 ≤ z 1) {t : ℝ}
    (h : tangent t z = 0) : z = curve t := by
  have hs : (z 0 - t)^2 = 0 := by
    dsimp [tangent] at h
    nlinarith [sq_nonneg (z 0 - t)]
  have hx : z 0 = t := sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
  have hy : z 1 = t^2 := by
    dsimp [tangent] at h
    rw [hx] at h
    nlinarith
  ext i
  fin_cases i <;> simp [curve, hx, hy]

set_option maxHeartbeats 1000000 in
lemma curve_extreme {S : Set Point} (hS : ∀ z ∈ S, z 0 ^ 2 ≤ z 1)
    {t : ℝ} (ht : curve t ∈ S) : curve t ∈ S.extremePoints ℝ := by
  refine mem_extremePoints_iff_left.mpr ⟨ht, ?_⟩
  intro z hz w hw hzw
  rcases hzw with ⟨a,b,ha,hb,hab,he⟩
  have he0 := congrFun he 0
  have he1 := congrFun he 1
  change a*z 0 + b*w 0 = t at he0
  change a*z 1 + b*w 1 = t^2 at he1
  have hz0 := tangent_nonneg (hS z hz) t
  have hw0 := tangent_nonneg (hS w hw) t
  have hall : a*tangent t z + b*tangent t w = 0 := by
    dsimp [tangent]
    calc
      a*(z 1-2*t*z 0+t^2)+b*(w 1-2*t*w 0+t^2) =
          (a*z 1+b*w 1)-2*t*(a*z 0+b*w 0)+(a+b)*t^2 := by ring
      _ = 0 := by rw [he0,he1,hab]; ring
  have hzmul : a*tangent t z = 0 := by
    have hh := mul_nonneg hb.le hw0
    have hh' := mul_nonneg ha.le hz0
    linarith
  have hzero : tangent t z = 0 := (mul_eq_zero.mp hzmul).resolve_left ha.ne'
  exact tangent_zero (hS z hz) hzero

set_option maxHeartbeats 1000000 in
theorem not_finite_hull {S : Set Point} {a b : ℝ} (hab : a < b)
    (hS : ∀ z ∈ S, z 0 ^ 2 ≤ z 1)
    (hcurve : ∀ t ∈ Icc a b, curve t ∈ S) :
    ¬ ∃ P : Finset Point, S = convexHull ℝ (P : Set Point) := by
  rintro ⟨P,hP⟩
  have hmem : ∀ t ∈ Icc a b, curve t ∈ (P : Set Point) := by
    intro t ht
    have he := curve_extreme hS (hcurve t ht)
    rw [hP] at he
    exact extremePoints_convexHull_subset he
  have hs : Icc a b ⊆ (fun z : Point => z 0) '' (P : Set Point) := by
    intro t ht
    exact ⟨curve t,hmem t ht,rfl⟩
  have hf := (P.finite_toSet.image (fun z : Point => z 0)).subset hs
  exact (Icc_infinite hab) hf



open scoped BigOperators

variable {E : Type} [AddCommGroup E] [Module ℝ E]

set_option maxHeartbeats 1000000 in
theorem not_finite_face {S : Set E} (d x y : E →ₗ[ℝ] ℝ) {D a b : ℝ}
    (hab : a < b) (hmax : ∀ v ∈ S, d v ≤ D)
    (hpar : ∀ v ∈ S, d v = D → (x v)^2 ≤ y v)
    (hwit : ∀ t ∈ Icc a b, ∃ v ∈ S, d v = D ∧ x v = t ∧ y v = t^2) :
    ¬ ∃ P : Finset E, S = convexHull ℝ (P : Set E) := by
  classical
  rintro ⟨P,hP⟩
  have hPS : ∀ v ∈ (P : Set E), v ∈ S := by
    intro v hv
    rw [hP]
    exact subset_convexHull ℝ (P : Set E) hv
  have hmem : ∀ t ∈ Icc a b, t ∈ x '' (P : Set E) := by
    intro t ht
    obtain ⟨v,hv,hdv,hxv,hyv⟩ := hwit t ht
    rw [hP] at hv
    obtain ⟨ι,inst,w,z,hw0,hw1,hz,he⟩ := mem_convexHull_iff_exists_fintype.mp hv
    letI : Fintype ι := inst
    have hdz : ∀ i, d (z i) ≤ D := fun i => hmax _ (hPS _ (hz i))
    have hed : (∑ i, w i * d (z i)) = D := by
      have hh := congrArg d he
      simpa only [map_sum,map_smul,smul_eq_mul,hdv] using hh
    have hex : (∑ i, w i * x (z i)) = t := by
      have hh := congrArg x he
      simpa only [map_sum,map_smul,smul_eq_mul,hxv] using hh
    have hey : (∑ i, w i * y (z i)) = t^2 := by
      have hh := congrArg y he
      simpa only [map_sum,map_smul,smul_eq_mul,hyv] using hh
    have hdef : (∑ i, w i * (D - d (z i))) = 0 := by
      calc
        (∑ i, w i * (D - d (z i))) = (∑ i, w i) * D - ∑ i, w i*d (z i) := by
          simp_rw [mul_sub]
          rw [Finset.sum_sub_distrib,Finset.sum_mul]
        _ = 0 := by rw [hw1,hed]; ring
    have hdef0 : ∀ i, w i * (D - d (z i)) = 0 := by
      intro i
      apply le_antisymm
      · calc
          w i * (D-d (z i)) ≤ ∑ j, w j * (D-d (z j)) :=
            Finset.single_le_sum (fun j _ => mul_nonneg (hw0 j) (sub_nonneg.mpr (hdz j)))
              (Finset.mem_univ i)
          _ = 0 := hdef
      · exact mul_nonneg (hw0 i) (sub_nonneg.mpr (hdz i))
    have hface : ∀ i, w i ≠ 0 → d (z i) = D := by
      intro i hi
      exact (sub_eq_zero.mp ((mul_eq_zero.mp (hdef0 i)).resolve_left hi)).symm
    let f : ι → ℝ := fun i => y (z i) - 2*t*x (z i) + t^2
    have hfn : ∀ i, 0 ≤ w i * f i := by
      intro i
      by_cases hi : w i = 0
      · simp [hi]
      · have hq := hpar _ (hPS _ (hz i)) (hface i hi)
        have hf : 0 ≤ f i := by dsimp [f]; nlinarith [sq_nonneg (x (z i)-t)]
        exact mul_nonneg (hw0 i) hf
    have hfs : (∑ i, w i * f i) = 0 := by
      calc
        (∑ i, w i * f i) = (∑ i, w i*y (z i)) - 2*t*(∑ i, w i*x (z i)) +
            (∑ i, w i)*t^2 := by
          simp only [f]
          simp_rw [mul_add,mul_sub]
          rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_mul]
          congr 2
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = 0 := by rw [hey,hex,hw1]; ring
    have hpos : ∃ i, 0 < w i := by
      by_contra hh
      push_neg at hh
      have hwz : ∀ i, w i = 0 := fun i => le_antisymm (hh i) (hw0 i)
      simp only [hwz,Finset.sum_const_zero] at hw1
      norm_num at hw1
    obtain ⟨i,hi⟩ := hpos
    have hfi : w i * f i = 0 := by
      apply le_antisymm
      · calc
          w i * f i ≤ ∑ j, w j * f j :=
            Finset.single_le_sum (fun j _ => hfn j) (Finset.mem_univ i)
          _ = 0 := hfs
      · exact hfn i
    have hfi0 : f i = 0 := (mul_eq_zero.mp hfi).resolve_left hi.ne'
    have hq := hpar _ (hPS _ (hz i)) (hface i hi.ne')
    have hxi : x (z i) = t := by
      dsimp [f] at hfi0
      nlinarith [sq_nonneg (x (z i)-t)]
    exact ⟨z i,hz i,hxi⟩
  have hsub : Icc a b ⊆ x '' (P : Set E) := hmem
  exact (Icc_infinite hab) ((P.finite_toSet.image x).subset hsub)


end PatternParabola


namespace PatternSource
open PatternCore PatternPath PatternDecode

noncomputable def rawGood {n : ℕ} (p : PatternCore.Perm n) (label : Fin n → Fin 3)
    (S : Finset (Fin n)) (c : Fin 3) : Finset (Fin n) := by
  classical
  exact S.filter (fun u => Good p S u ∧ label u = c)

structure Spec {n : ℕ} (p : PatternCore.Perm n) (label : Fin n → Fin 3) : Prop where
  degree : ∀ u, (neighbors p u).card ≤ 22
  band : ∀ i j, InvAdj p i j → i.val ≤ j.val+39 ∧ j.val ≤ i.val+39
  recognition : ∀ S u, Good p S u → FitsLetter p (twinsIn p S u) (label u)
  tangent : ∀ S tau, tau ∈ Set.Icc (0 : ℝ) 1 →
    -123*((badVertices p S).card : ℝ) ≤ ((rawGood p label S 2).card : ℝ) -
      2*tau*(((rawGood p label S 1).card+(rawGood p label S 2).card : ℕ) : ℝ) + tau^2*(S.card : ℝ)

set_option maxHeartbeats 1000000 in
lemma sourceLabel_pack {r : ℕ} (p : Fin 3 → ℝ) (i : Fin (2*r)) (a : Fin 10) :
    sourceLabel p r (pack (i,a)) = physicalWord p r i := by
  have h := sourceLabel_pathPack p r (firstSwap r i) a
  rw [pathPack_apply,firstSwap_twice] at h
  exact h

set_option maxHeartbeats 1000000 in
lemma leaf_spec {r : ℕ} (t : ℝ) (ht : t ∈ Set.Icc (1/3 : ℝ) (2/3)) :
    Spec (wordHost (PatternBalanced.probabilities t) r)
      (sourceLabel (PatternBalanced.probabilities t) r) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro v
    obtain ⟨⟨i,a⟩,rfl⟩ := pack.surjective v
    exact inflated_letters_degree _ _ _
  · intro i j hij
    exact inflate_band _ _ (oscillation_band r) hij
  · intro S v hv
    obtain ⟨⟨i,a⟩,rfl⟩ := pack.surjective v
    rw [sourceLabel_pack]
    exact good_fiber_fits _ S i a hv
  · intro S tau htau
    exact leaf_tangent_budget t ht S tau htau

end PatternSource

namespace PatternComponents
open PatternCore PatternPath PatternDecode

set_option maxHeartbeats 1000000 in
lemma mask_filter {m n : ℕ} (e : Fin m ↪o Fin n) (S : Finset (Fin n))
    (P : Fin n → Prop) [DecidablePred P] :
    mask e (S.filter P) = (mask e S).filter (fun i => P (e i)) := by
  classical
  ext i
  simp [mask,and_assoc]

set_option maxHeartbeats 1000000 in
lemma filter_card_split {m n : ℕ} (S : Finset (Fin (m+n)))
    (P : Fin (m+n) → Prop) [DecidablePred P] :
    (S.filter P).card =
      ((mask (leftEmbedding m n) S).filter (fun i => P (leftEmbedding m n i))).card +
      ((mask (rightEmbedding m n) S).filter (fun i => P (rightEmbedding m n i))).card := by
  rw [sum_mask_card (S.filter P),mask_filter,mask_filter]

set_option maxHeartbeats 1000000 in
lemma sum_disjoint_neighbors {m n : ℕ} (p : PatternCore.Perm m) (q : PatternCore.Perm n)
    (i : Fin m) (j : Fin n) :
    Disjoint (neighbors (directSum p q) (leftEmbedding m n i))
      (neighbors (directSum p q) (rightEmbedding m n j)) := by
  classical
  rw [sumNeighbors_left,sumNeighbors_right]
  apply Finset.disjoint_left.mpr
  intro v hv hw
  obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hv
  obtain ⟨b,_,hb⟩ := Finset.mem_image.mp hw
  have hh := congrArg Fin.val (ha.trans hb.symm)
  change a.val = m+b.val at hh
  have ha' := a.isLt
  omega

set_option maxHeartbeats 1000000 in
lemma component_twins {m n : ℕ} (p : PatternCore.Perm m) (host : PatternCore.Perm n)
    (e : Fin m ↪o Fin n) (hn : ∀ u, neighbors host (e u) = (neighbors p u).image e)
    (S : Finset (Fin n)) (u : Fin m)
    (hcross : ∀ v, v ∉ Set.range e → Disjoint (neighbors host (e u)) (neighbors host v))
    (hu : Good host S (e u)) :
    (twinsIn p (mask e S) u).image e = twinsIn host S (e u) := by
  classical
  have hd : ∀ v, ((retainedNeighbors host S (e u)) \ (retainedNeighbors host S (e v))).card =
      ((retainedNeighbors p (mask e S) u) \ (retainedNeighbors p (mask e S) v)).card := by
    intro v
    rw [component_retained p host e hn S u,component_retained p host e hn S v,
      ← Finset.image_sdiff _ _ e.injective,Finset.card_image_of_injective _ e.injective]
  ext v
  constructor
  · intro hv
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
    have hh := Finset.mem_filter.mp hj
    apply Finset.mem_filter.mpr
    refine ⟨(Finset.mem_filter.mp hh.1).2,?_⟩
    rw [hd j]
    exact hh.2
  · intro hv
    have hh := Finset.mem_filter.mp hv
    have hrange : v ∈ Set.range e := by
      by_contra hnot
      have hdis : Disjoint (retainedNeighbors host S (e u)) (retainedNeighbors host S v) :=
        (hcross v hnot).mono Finset.inter_subset_left Finset.inter_subset_left
      have hzero := Finset.disjoint_iff_inter_eq_empty.mp hdis
      have hcard := Finset.card_sdiff_add_card_inter
        (retainedNeighbors host S (e u)) (retainedNeighbors host S v)
      rw [hzero,Finset.card_empty,hu.2.1] at hcard
      omega
    obtain ⟨j,rfl⟩ := hrange
    refine Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨?_,?_⟩,rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh.1⟩
    · rw [← hd j]
      exact hh.2

set_option maxHeartbeats 1000000 in
lemma fits_pushforward {m n : ℕ} {p : PatternCore.Perm m} {host : PatternCore.Perm n}
    {e : Fin m ↪o Fin n} (he : SameRel p host e) {T : Finset (Fin m)} {c : Fin 3}
    (hc : FitsLetter p T c) : FitsLetter host (T.image e) c := by
  obtain ⟨f,hfr,hfrel⟩ := hc
  refine ⟨f.trans e,?_,?_⟩
  · change Set.range (e ∘ f) = _
    rw [Set.range_comp,hfr,Finset.coe_image]
  · intro a b
    exact (hfrel a b).trans (he (f a) (f b))

set_option maxHeartbeats 1000000 in
lemma sameRel_left {m n : ℕ} (p : PatternCore.Perm m) (q : PatternCore.Perm n) :
    SameRel p (directSum p q) (leftEmbedding m n) := by
  intro i j
  simp only [leftEmbedding_apply,directSum_left,Fin.lt_def,Fin.val_castAdd]

set_option maxHeartbeats 1000000 in
lemma sameRel_right {m n : ℕ} (p : PatternCore.Perm m) (q : PatternCore.Perm n) :
    SameRel q (directSum p q) (rightEmbedding m n) := by
  intro i j
  simp only [rightEmbedding_apply,directSum_right,Fin.lt_def,Fin.val_natAdd,
    Nat.add_lt_add_iff_left]

set_option maxHeartbeats 1000000 in
lemma sum_band {m n : ℕ} (p : PatternCore.Perm m) (q : PatternCore.Perm n)
    (hp : ∀ i j, InvAdj p i j → i.val ≤ j.val+39 ∧ j.val ≤ i.val+39)
    (hq : ∀ i j, InvAdj q i j → i.val ≤ j.val+39 ∧ j.val ≤ i.val+39) :
    ∀ i j, InvAdj (directSum p q) i j → i.val ≤ j.val+39 ∧ j.val ≤ i.val+39 := by
  intro i j hij
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases i with
  | inl i =>
    cases j with
    | inl j => exact hp i j ((adj_left p q i j).mp hij)
    | inr j => exact False.elim (adj_cross p q i j hij)
  | inr i =>
    cases j with
    | inl j => exact False.elim (adj_cross p q j i (invAdj_symm.mp hij))
    | inr j =>
      have hh := hq i j ((adj_right p q i j).mp hij)
      change m+i.val ≤ m+j.val+39 ∧ m+j.val ≤ m+i.val+39
      omega

end PatternComponents

namespace PatternSource
open PatternCore PatternPath PatternDecode PatternComponents

 def sumLabel {m n : ℕ} (lp : Fin m → Fin 3) (lq : Fin n → Fin 3) (u : Fin (m+n)) : Fin 3 :=
  Sum.elim lp lq (finSumFinEquiv.symm u)

set_option maxHeartbeats 1000000 in
@[simp] lemma sumLabel_left {m n : ℕ} (lp : Fin m → Fin 3) (lq : Fin n → Fin 3) (i : Fin m) :
    sumLabel lp lq (Fin.castAdd n i) = lp i := by simp [sumLabel]
set_option maxHeartbeats 1000000 in
@[simp] lemma sumLabel_right {m n : ℕ} (lp : Fin m → Fin 3) (lq : Fin n → Fin 3) (i : Fin n) :
    sumLabel lp lq (Fin.natAdd m i) = lq i := by simp [sumLabel]

set_option maxHeartbeats 1000000 in
lemma raw_split {m n : ℕ} (p : PatternCore.Perm m) (q : PatternCore.Perm n)
    (lp : Fin m → Fin 3) (lq : Fin n → Fin 3) (S : Finset (Fin (m+n))) (c : Fin 3) :
    (rawGood (directSum p q) (sumLabel lp lq) S c).card =
      (rawGood p lp (mask (leftEmbedding m n) S) c).card +
      (rawGood q lq (mask (rightEmbedding m n) S) c).card := by
  classical
  unfold rawGood
  rw [filter_card_split]
  congr 1
  · apply congrArg Finset.card
    apply Finset.filter_congr
    intro i hi
    rw [component_good p (directSum p q) (leftEmbedding m n) (sumNeighbors_left p q) S i]
    simp only [leftEmbedding_apply,sumLabel_left]
  · apply congrArg Finset.card
    apply Finset.filter_congr
    intro i hi
    rw [component_good q (directSum p q) (rightEmbedding m n) (sumNeighbors_right p q) S i]
    simp only [rightEmbedding_apply,sumLabel_right]

set_option maxHeartbeats 1000000 in
lemma bad_split {m n : ℕ} (p : PatternCore.Perm m) (q : PatternCore.Perm n)
    (S : Finset (Fin (m+n))) :
    (badVertices (directSum p q) S).card =
      (badVertices p (mask (leftEmbedding m n) S)).card +
      (badVertices q (mask (rightEmbedding m n) S)).card := by
  classical
  unfold badVertices
  rw [filter_card_split]
  congr 1
  · apply congrArg Finset.card
    apply Finset.filter_congr
    intro i hi
    rw [component_degree p (directSum p q) (leftEmbedding m n) (sumNeighbors_left p q) S i]
  · apply congrArg Finset.card
    apply Finset.filter_congr
    intro i hi
    rw [component_degree q (directSum p q) (rightEmbedding m n) (sumNeighbors_right p q) S i]

set_option maxHeartbeats 1000000 in
lemma spec_sum {m n : ℕ} {p : PatternCore.Perm m} {q : PatternCore.Perm n}
    {lp : Fin m → Fin 3} {lq : Fin n → Fin 3} (sp : Spec p lp) (sq : Spec q lq) :
    Spec (directSum p q) (sumLabel lp lq) := by
  classical
  refine ⟨?_,sum_band p q sp.band sq.band,?_,?_⟩
  · intro u
    obtain ⟨u,rfl⟩ := finSumFinEquiv.surjective u
    cases u with
    | inl i =>
      change (neighbors (directSum p q) (leftEmbedding m n i)).card ≤ 22
      rw [sumNeighbors_left,Finset.card_image_of_injective _ (leftEmbedding m n).injective]
      exact sp.degree i
    | inr i =>
      change (neighbors (directSum p q) (rightEmbedding m n i)).card ≤ 22
      rw [sumNeighbors_right,Finset.card_image_of_injective _ (rightEmbedding m n).injective]
      exact sq.degree i
  · intro S u hu
    obtain ⟨u,rfl⟩ := finSumFinEquiv.surjective u
    cases u with
    | inl i =>
      have hg := (component_good p (directSum p q) (leftEmbedding m n) (sumNeighbors_left p q) S i).mp hu
      have hf := fits_pushforward (sameRel_left p q) (sp.recognition _ _ hg)
      have hcross : ∀ v, v ∉ Set.range (leftEmbedding m n) →
          Disjoint (neighbors (directSum p q) (leftEmbedding m n i)) (neighbors (directSum p q) v) := by
        intro v hv
        obtain ⟨v,rfl⟩ := finSumFinEquiv.surjective v
        cases v with
        | inl j => exact False.elim (hv ⟨j,rfl⟩)
        | inr j => exact sum_disjoint_neighbors p q i j
      rw [component_twins p (directSum p q) (leftEmbedding m n) (sumNeighbors_left p q) S i hcross hu] at hf
      simpa only [finSumFinEquiv_apply_left,sumLabel_left,leftEmbedding_apply] using hf
    | inr i =>
      have hg := (component_good q (directSum p q) (rightEmbedding m n) (sumNeighbors_right p q) S i).mp hu
      have hf := fits_pushforward (sameRel_right p q) (sq.recognition _ _ hg)
      have hcross : ∀ v, v ∉ Set.range (rightEmbedding m n) →
          Disjoint (neighbors (directSum p q) (rightEmbedding m n i)) (neighbors (directSum p q) v) := by
        intro v hv
        obtain ⟨v,rfl⟩ := finSumFinEquiv.surjective v
        cases v with
        | inl j => exact (sum_disjoint_neighbors p q j i).symm
        | inr j => exact False.elim (hv ⟨j,rfl⟩)
      rw [component_twins q (directSum p q) (rightEmbedding m n) (sumNeighbors_right p q) S i hcross hu] at hf
      simpa only [finSumFinEquiv_apply_right,sumLabel_right,rightEmbedding_apply] using hf
  · intro S tau htau
    have h1 := sp.tangent (mask (leftEmbedding m n) S) tau htau
    have h2 := sq.tangent (mask (rightEmbedding m n) S) tau htau
    rw [bad_split,raw_split,raw_split,sum_mask_card S]
    push_cast at h1 h2 ⊢
    nlinarith

set_option maxHeartbeats 1000000 in
theorem source_spec {n : ℕ} {p : PatternCore.Perm n} (h : PatternClass.Source n p) :
    ∃ label : Fin n → Fin 3, Spec p label := by
  induction h with
  | generator t ht r hr =>
    exact ⟨sourceLabel (PatternBalanced.probabilities t) r,leaf_spec t ht⟩
  | sum hP hQ ihP ihQ =>
    obtain ⟨lp,hp⟩ := ihP
    obtain ⟨lq,hq⟩ := ihQ
    exact ⟨sumLabel lp lq,spec_sum hp hq⟩

end PatternSource


namespace PatternWindow
open scoped BigOperators

noncomputable def centers (n : ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun u => 100 ≤ u.val ∧ u.val+100 < n)

noncomputable def boundary (n : ℕ) : Finset (Fin n) := Finset.univ \ centers n

set_option maxHeartbeats 1000000 in
lemma boundary_card (n : ℕ) : (boundary n).card ≤ 200 := by
  classical
  have hs : (boundary n).image Fin.val ⊆
      (Finset.range 100) ∪ ((Finset.range 100).image (fun j => n-1-j)) := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
    have hnot : ¬ (100 ≤ u.val ∧ u.val+100 < n) := by
      intro hh
      exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
    by_cases hfirst : u.val < 100
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hfirst)
    · apply Finset.mem_union_right
      have hu' := u.isLt
      exact Finset.mem_image.mpr ⟨n-1-u.val,Finset.mem_range.mpr (by omega),by omega⟩
  have hcard := Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ Fin.val_injective] at hcard
  have hu := Finset.card_union_le (Finset.range 100)
    ((Finset.range 100).image (fun j => n-1-j))
  have hi := Finset.card_image_le (s := Finset.range 100) (f := fun j => n-1-j)
  rw [Finset.card_range] at hu hi
  omega

set_option maxHeartbeats 1000000 in
lemma center_sum_bounds {n : ℕ} (f : Fin n → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ u, f u ∈ Set.Icc (0 : ℝ) M) :
    (∑ u ∈ centers n, f u) ≤ ∑ u, f u ∧
      (∑ u, f u) ≤ (∑ u ∈ centers n, f u)+200*M := by
  classical
  have he : (∑ u ∈ boundary n, f u)+(∑ u ∈ centers n, f u) = ∑ u, f u :=
    Finset.sum_sdiff (Finset.subset_univ (centers n))
  have h0 : 0 ≤ ∑ u ∈ boundary n, f u := Finset.sum_nonneg (fun u _ => (hf u).1)
  have h1 : (∑ u ∈ boundary n, f u) ≤ 200*M := by
    calc
      _ ≤ ∑ u ∈ boundary n, M := Finset.sum_le_sum (fun u _ => (hf u).2)
      _ = ((boundary n).card : ℝ)*M := by simp
      _ ≤ 200*M := mul_le_mul_of_nonneg_right (by exact_mod_cast boundary_card n) hM
  constructor <;> linarith

def centerEmbedding (n : ℕ) : Fin (n+1-201) ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun j => ⟨j.val+100,by have hj := j.isLt; omega⟩) (by
    intro i j hij
    change i.val+100 < j.val+100
    omega)

set_option maxHeartbeats 1000000 in
lemma centers_image (n : ℕ) : Finset.univ.image (centerEmbedding n) = centers n := by
  classical
  ext v
  constructor
  · intro hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    have hj := j.isLt
    change 100 ≤ j.val+100 ∧ j.val+100+100 < n
    omega
  · intro hv
    have hh := (Finset.mem_filter.mp hv).2
    let j : Fin (n+1-201) := ⟨v.val-100,by omega⟩
    refine Finset.mem_image.mpr ⟨j,Finset.mem_univ _,?_⟩
    apply Fin.ext
    change v.val-100+100=v.val
    omega

set_option maxHeartbeats 1000000 in
lemma centers_sum {n : ℕ} (f : Fin n → ℝ) :
    (∑ u ∈ centers n, f u) = ∑ j : Fin (n+1-201), f (centerEmbedding n j) := by
  classical
  rw [← centers_image n,Finset.sum_image]
  intro i hi j hj hij
  exact (centerEmbedding n).injective hij

set_option maxHeartbeats 1000000 in
lemma centerEmbedding_window (n : ℕ) (j : Fin (n+1-201))
    (fits : j.val+201 ≤ n) : centerEmbedding n j = PatternCore.windowEmb j.val fits center := by
  apply Fin.ext
  rfl

end PatternWindow

namespace PatternSource
open PatternCore PatternPath PatternDecode PatternTransport

set_option maxHeartbeats 1000000 in
lemma raw_image {k n : ℕ} {q : PatternCore.Perm k} {p : PatternCore.Perm n}
    {e : Fin k ↪o Fin n} (he : SameRel q p e) (label : Fin n → Fin 3) (c : Fin 3) :
    (rawGood q (label ∘ e) Finset.univ c).image e =
      rawGood p label (Finset.univ.image e) c := by
  classical
  ext v
  constructor
  · intro hv
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
    have hh := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,
      (good_iff he j).mp hh.1,hh.2⟩
  · intro hv
    have hh := Finset.mem_filter.mp hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hh.1
    exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(good_iff he j).mpr hh.2.1,hh.2.2⟩,rfl⟩

set_option maxHeartbeats 1000000 in
lemma bad_image {k n : ℕ} {q : PatternCore.Perm k} {p : PatternCore.Perm n}
    {e : Fin k ↪o Fin n} (he : SameRel q p e) :
    (badVertices q Finset.univ).image e = badVertices p (Finset.univ.image e) := by
  classical
  have hd : ∀ j, (retainedNeighbors q Finset.univ j).card =
      (retainedNeighbors p (Finset.univ.image e) (e j)).card := by
    intro j
    simpa only [retainedNeighbors,Finset.inter_univ] using degree_eq he j
  ext v
  constructor
  · intro hv
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,?_⟩
    rw [← hd j]
    exact (Finset.mem_filter.mp hj).2
  · intro hv
    have hh := Finset.mem_filter.mp hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hh.1
    refine Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
    rw [hd j]
    exact hh.2

set_option maxHeartbeats 1000000 in
lemma pattern_tangent {k n : ℕ} {q : PatternCore.Perm k} {p : PatternCore.Perm n}
    {e : Fin k ↪o Fin n} (he : SameRel q p e) {label : Fin n → Fin 3} (sp : Spec p label)
    (tau : ℝ) (htau : tau ∈ Set.Icc (0 : ℝ) 1) :
    -123*((badVertices q Finset.univ).card : ℝ) ≤
      ((rawGood q (label ∘ e) Finset.univ 2).card : ℝ) -
      2*tau*(((rawGood q (label ∘ e) Finset.univ 1).card+
        (rawGood q (label ∘ e) Finset.univ 2).card : ℕ) : ℝ) + tau^2*(k : ℝ) := by
  have h := sp.tangent (Finset.univ.image e) tau htau
  have hr (c : Fin 3) := congrArg Finset.card (raw_image he label c)
  have hb := congrArg Finset.card (bad_image he)
  simp only [Finset.card_image_of_injective _ e.injective] at hr hb
  rw [← hb,← hr 2,← hr 1,Finset.card_image_of_injective _ e.injective,
    Finset.card_univ,Fintype.card_fin] at h
  exact h

set_option maxHeartbeats 1000000 in
lemma pattern_degree {k n : ℕ} {q : PatternCore.Perm k} {p : PatternCore.Perm n}
    {e : Fin k ↪o Fin n} (he : SameRel q p e) {label : Fin n → Fin 3} (sp : Spec p label) :
    ∀ u, (neighbors q u).card ≤ 22 := by
  intro u
  rw [degree_eq he u]
  exact (retained_degree_le _ _ _).trans (sp.degree _)

set_option maxHeartbeats 1000000 in
lemma pattern_fits {k n : ℕ} {q : PatternCore.Perm k} {p : PatternCore.Perm n}
    {e : Fin k ↪o Fin n} (he : SameRel q p e) {label : Fin n → Fin 3} (sp : Spec p label)
    (u : Fin k) (hu : Good q Finset.univ u) : FitsLetter q (twins q u) (label (e u)) :=
  fits_pullback he u _ (sp.recognition _ _ ((good_iff he u).mp hu))

set_option maxHeartbeats 1000000 in
lemma pattern_decode {k n : ℕ} {q : PatternCore.Perm k} {p : PatternCore.Perm n}
    {e : Fin k ↪o Fin n} (he : SameRel q p e) {label : Fin n → Fin 3} (sp : Spec p label)
    (u : Fin k) : localDecode q u =
      @ite (Option (Fin 3)) (Good q Finset.univ u) (Classical.propDecidable _)
        (some (label (e u))) none := by
  classical
  by_cases hu : Good q Finset.univ u
  · simp only [localDecode,if_pos hu]
    exact decode_of_fits (pattern_fits he sp u hu)
  · simp only [localDecode,if_neg hu]

end PatternSource

namespace PatternStats
open PatternCore PatternPath PatternDecode PatternSource PatternTransport PatternWindow
open scoped BigOperators

noncomputable def globalX {n : ℕ} (q : PatternCore.Perm n) (label : Fin n → Fin 3) (u : Fin n) : ℝ := by
  classical
  exact if Good q Finset.univ u ∧ (label u=1 ∨ label u=2) then 1 else 0
noncomputable def globalY {n : ℕ} (q : PatternCore.Perm n) (label : Fin n → Fin 3) (u : Fin n) : ℝ := by
  classical
  exact if Good q Finset.univ u ∧ label u=2 then 1 else 0

set_option maxHeartbeats 1000000 in
lemma globalX_bounds {n : ℕ} (q : PatternCore.Perm n) (label : Fin n → Fin 3) (u : Fin n) :
    globalX q label u ∈ Set.Icc (0 : ℝ) 1 := by
  unfold globalX
  split_ifs <;> constructor <;> norm_num
set_option maxHeartbeats 1000000 in
lemma globalY_bounds {n : ℕ} (q : PatternCore.Perm n) (label : Fin n → Fin 3) (u : Fin n) :
    globalY q label u ∈ Set.Icc (0 : ℝ) 1 := by
  unfold globalY
  split_ifs <;> constructor <;> norm_num

set_option maxHeartbeats 1000000 in
lemma x_split (G : Prop) [Decidable G] (c : Fin 3) :
    (if G ∧ (c=1 ∨ c=2) then (1 : ℝ) else 0) =
      (if G ∧ c=1 then 1 else 0)+(if G ∧ c=2 then 1 else 0) := by
  by_cases hG : G <;> fin_cases c <;> simp [hG]

set_option maxHeartbeats 1000000 in
lemma total_x {n : ℕ} (q : PatternCore.Perm n) (label : Fin n → Fin 3) :
    (∑ u, globalX q label u) =
      (((rawGood q label Finset.univ 1).card+(rawGood q label Finset.univ 2).card : ℕ) : ℝ) := by
  classical
  simp only [globalX,x_split,Finset.sum_add_distrib]
  simp [rawGood]

set_option maxHeartbeats 1000000 in
lemma total_y {n : ℕ} (q : PatternCore.Perm n) (label : Fin n → Fin 3) :
    (∑ u, globalY q label u) = ((rawGood q label Finset.univ 2).card : ℝ) := by
  classical
  simp [globalY,rawGood]

noncomputable def wX (q : PatternCore.Perm 201) : ℝ := xWeight q center
noncomputable def wY (q : PatternCore.Perm 201) : ℝ := yWeight q center
noncomputable def wD (q : PatternCore.Perm 201) : ℝ := (neighbors q center).card

set_option maxHeartbeats 1000000 in
lemma window_x {k n : ℕ} {q : PatternCore.Perm k} {p : PatternCore.Perm n}
    {e : Fin k ↪o Fin n} (he : SameRel q p e) {label : Fin n → Fin 3} (sp : Spec p label)
    (start : ℕ) (fits : start+201 ≤ k) :
    wX (atPattern q start) = globalX q (label ∘ e) (windowEmb start fits center) := by
  classical
  have hband : ∀ i j, InvAdj q i j → i.val ≤ j.val+39 ∧ j.val ≤ i.val+39 :=
    fun i j hij => inherited_band he 39 sp.band hij
  have hew : SameRel (atPattern q start : PatternCore.Perm 201) q (windowEmb start fits) :=
    atPattern_sameRel q start fits
  have hec : SameRel (atPattern q start : PatternCore.Perm 201) p ((windowEmb start fits).trans e) := by
    intro i j
    exact (hew i j).trans (he (windowEmb start fits i) (windowEmb start fits j))
  have hd := pattern_decode hec sp center
  by_cases hg : Good q Finset.univ (windowEmb start fits center)
  · have hwg := (window_good q hband start fits).mpr hg
    rw [if_pos hwg] at hd
    simp [wX,xWeight,hd,globalX,hg]
  · have hwg : ¬ Good (atPattern q start : PatternCore.Perm 201) Finset.univ center :=
      fun hh => hg ((window_good q hband start fits).mp hh)
    rw [if_neg hwg] at hd
    simp [wX,xWeight,hd,globalX,hg]

set_option maxHeartbeats 1000000 in
lemma window_y {k n : ℕ} {q : PatternCore.Perm k} {p : PatternCore.Perm n}
    {e : Fin k ↪o Fin n} (he : SameRel q p e) {label : Fin n → Fin 3} (sp : Spec p label)
    (start : ℕ) (fits : start+201 ≤ k) :
    wY (atPattern q start) = globalY q (label ∘ e) (windowEmb start fits center) := by
  classical
  have hband : ∀ i j, InvAdj q i j → i.val ≤ j.val+39 ∧ j.val ≤ i.val+39 :=
    fun i j hij => inherited_band he 39 sp.band hij
  have hew : SameRel (atPattern q start : PatternCore.Perm 201) q (windowEmb start fits) :=
    atPattern_sameRel q start fits
  have hec : SameRel (atPattern q start : PatternCore.Perm 201) p ((windowEmb start fits).trans e) := by
    intro i j
    exact (hew i j).trans (he (windowEmb start fits i) (windowEmb start fits j))
  have hd := pattern_decode hec sp center
  by_cases hg : Good q Finset.univ (windowEmb start fits center)
  · have hwg := (window_good q hband start fits).mpr hg
    rw [if_pos hwg] at hd
    simp [wY,yWeight,hd,globalY,hg]
  · have hwg : ¬ Good (atPattern q start : PatternCore.Perm 201) Finset.univ center :=
      fun hh => hg ((window_good q hband start fits).mp hh)
    rw [if_neg hwg] at hd
    simp [wY,yWeight,hd,globalY,hg]

set_option maxHeartbeats 1000000 in
lemma observable_x {k n : ℕ} {q : PatternCore.Perm k} {p : PatternCore.Perm n}
    {e : Fin k ↪o Fin n} (he : SameRel q p e) {label : Fin n → Fin 3} (sp : Spec p label) :
    observable wX (fun pat => frequency pat q) =
      (∑ u ∈ centers k, globalX q (label ∘ e) u)/(k : ℝ) := by
  rw [observable_frequency,centers_sum,Finset.sum_range]
  apply congrArg (fun z : ℝ => z/(k : ℝ))
  apply Finset.sum_congr rfl
  intro j hj
  have fits : j.val+201 ≤ k := by have hj' := j.isLt; omega
  rw [centerEmbedding_window k j fits]
  exact window_x he sp j.val fits

set_option maxHeartbeats 1000000 in
lemma observable_y {k n : ℕ} {q : PatternCore.Perm k} {p : PatternCore.Perm n}
    {e : Fin k ↪o Fin n} (he : SameRel q p e) {label : Fin n → Fin 3} (sp : Spec p label) :
    observable wY (fun pat => frequency pat q) =
      (∑ u ∈ centers k, globalY q (label ∘ e) u)/(k : ℝ) := by
  rw [observable_frequency,centers_sum,Finset.sum_range]
  apply congrArg (fun z : ℝ => z/(k : ℝ))
  apply Finset.sum_congr rfl
  intro j hj
  have fits : j.val+201 ≤ k := by have hj' := j.isLt; omega
  rw [centerEmbedding_window k j fits]
  exact window_y he sp j.val fits

set_option maxHeartbeats 1000000 in
lemma observable_degree {k : ℕ} (q : PatternCore.Perm k)
    (hband : ∀ i j, InvAdj q i j → i.val ≤ j.val+39 ∧ j.val ≤ i.val+39) :
    observable wD (fun pat => frequency pat q) =
      (∑ u ∈ centers k, ((neighbors q u).card : ℝ))/(k : ℝ) := by
  rw [observable_frequency,centers_sum,Finset.sum_range]
  apply congrArg (fun z : ℝ => z/(k : ℝ))
  apply Finset.sum_congr rfl
  intro j hj
  have fits : j.val+201 ≤ k := by have hj' := j.isLt; omega
  rw [centerEmbedding_window k j fits]
  dsimp [wD]
  exact_mod_cast window_degree q hband j.val fits

end PatternStats

namespace PatternStats
open PatternCore PatternPath PatternDecode PatternSource PatternTransport PatternWindow
open scoped BigOperators

set_option maxHeartbeats 1000000 in
lemma bad_real_budget {k : ℕ} (q : PatternCore.Perm k)
    (hmax : ∀ u, (neighbors q u).card ≤ 22) :
    ((badVertices q Finset.univ).card : ℝ) ≤
      22*(k : ℝ) - ∑ u, ((neighbors q u).card : ℝ) := by
  classical
  calc
    _ = ∑ u : Fin k, if (neighbors q u).card < 22 then (1 : ℝ) else 0 := by
      simp [badVertices,retainedNeighbors]
    _ ≤ ∑ u : Fin k, (22-((neighbors q u).card : ℝ)) := by
      apply Finset.sum_le_sum
      intro u hu
      have hd : ((neighbors q u).card : ℝ) ≤ 22 := by exact_mod_cast hmax u
      split_ifs with hlt
      · have hd' : ((neighbors q u).card : ℝ) < 22 := by exact_mod_cast hlt
        have hdNat : (neighbors q u).card+1 ≤ 22 := by omega
        have hdReal : ((neighbors q u).card : ℝ)+1 ≤ 22 := by exact_mod_cast hdNat
        linarith
      · linarith
    _ = _ := by rw [Finset.sum_sub_distrib]; simp; ring

set_option maxHeartbeats 1000000 in
lemma total_degree_bound {k : ℕ} (q : PatternCore.Perm k)
    (hmax : ∀ u, (neighbors q u).card ≤ 22) :
    (∑ u, ((neighbors q u).card : ℝ)) ≤ 22*(k : ℝ) := by
  calc
    _ ≤ ∑ u : Fin k, (22 : ℝ) := Finset.sum_le_sum (fun u _ => by exact_mod_cast hmax u)
    _ = _ := by simp; ring

set_option maxHeartbeats 1000000 in
lemma observable_degree_bound {k n : ℕ} {q : PatternCore.Perm k} {p : PatternCore.Perm n}
    {e : Fin k ↪o Fin n} (he : SameRel q p e) {label : Fin n → Fin 3} (sp : Spec p label) :
    observable wD (fun pat => frequency pat q) ∈ Set.Icc (0 : ℝ) 22 := by
  have hmax := pattern_degree he sp
  have hband : ∀ i j, InvAdj q i j → i.val ≤ j.val+39 ∧ j.val ≤ i.val+39 :=
    fun i j hij => inherited_band he 39 sp.band hij
  rw [observable_degree q hband]
  have hd : ∀ u, ((neighbors q u).card : ℝ) ∈ Set.Icc (0 : ℝ) 22 :=
    fun u => ⟨Nat.cast_nonneg _,by exact_mod_cast hmax u⟩
  have hc := (center_sum_bounds (fun u => ((neighbors q u).card : ℝ)) 22 (by norm_num) hd).1
  have ht := total_degree_bound q hmax
  refine ⟨div_nonneg (Finset.sum_nonneg (fun u _ => Nat.cast_nonneg _)) (Nat.cast_nonneg _),?_⟩
  by_cases hk : k = 0
  · simp [hk]
  · apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hk)).mpr
    linarith

set_option maxHeartbeats 1000000 in
theorem pattern_window_budget {k n : ℕ} {q : PatternCore.Perm k} {p : PatternCore.Perm n}
    {e : Fin k ↪o Fin n} (he : SameRel q p e) {label : Fin n → Fin 3} (sp : Spec p label)
    (tau : ℝ) (htau : tau ∈ Set.Icc (0 : ℝ) 1) :
    -1000*(22-observable wD (fun pat => frequency pat q))-1000/(k : ℝ) ≤
      observable wY (fun pat => frequency pat q) -
        2*tau*observable wX (fun pat => frequency pat q)+tau^2 := by
  classical
  by_cases hk : k = 0
  · subst k
    have hz (w : PatternCore.Perm 201 → ℝ) : observable w (fun pat => frequency pat q) = 0 := by
      rw [observable_frequency]
      simp
    rw [hz wD,hz wY,hz wX]
    simp only [Nat.cast_zero,div_zero,mul_zero,sub_zero,zero_add]
    nlinarith [sq_nonneg tau]
  have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hmax := pattern_degree he sp
  have hband : ∀ i j, InvAdj q i j → i.val ≤ j.val+39 ∧ j.val ≤ i.val+39 :=
    fun i j hij => inherited_band he 39 sp.band hij
  let lab := label ∘ e
  let X : ℝ := ∑ u, globalX q lab u
  let Y : ℝ := ∑ u, globalY q lab u
  let D : ℝ := ∑ u, ((neighbors q u).card : ℝ)
  let Xc : ℝ := ∑ u ∈ centers k, globalX q lab u
  let Yc : ℝ := ∑ u ∈ centers k, globalY q lab u
  let Dc : ℝ := ∑ u ∈ centers k, ((neighbors q u).card : ℝ)
  let b : ℝ := (badVertices q Finset.univ).card
  have hraw : -123*b ≤ Y-2*tau*X+tau^2*(k : ℝ) := by
    have hh := pattern_tangent he sp tau htau
    rw [← total_x q lab,← total_y q lab] at hh
    exact hh
  have hXc : Xc ≤ X := (center_sum_bounds (globalX q lab) 1 (by norm_num) (globalX_bounds q lab)).1
  have hYc : Y ≤ Yc+200 := by
    simpa only [mul_one] using
      (center_sum_bounds (globalY q lab) 1 (by norm_num) (globalY_bounds q lab)).2
  have hd : ∀ u, ((neighbors q u).card : ℝ) ∈ Set.Icc (0 : ℝ) 22 :=
    fun u => ⟨Nat.cast_nonneg _,by exact_mod_cast hmax u⟩
  have hDc : Dc ≤ D := (center_sum_bounds (fun u => ((neighbors q u).card : ℝ)) 22 (by norm_num) hd).1
  have hD := total_degree_bound q hmax
  have hb := bad_real_budget q hmax
  have hdef : b ≤ 22*(k : ℝ)-Dc := by dsimp [b,D] at *; linarith
  have hdef0 : 0 ≤ 22*(k : ℝ)-Dc := by dsimp [D] at *; linarith
  have hmul := mul_le_mul_of_nonneg_left hXc (by nlinarith [htau.1] : 0 ≤ 2*tau)
  have hwindow : -123*(22*(k : ℝ)-Dc)-200 ≤ Yc-2*tau*Xc+tau^2*(k : ℝ) := by
    nlinarith
  rw [observable_x he sp,observable_y he sp,observable_degree q hband]
  change -1000*(22-Dc/(k : ℝ))-1000/(k : ℝ) ≤ Yc/(k : ℝ)-2*tau*(Xc/(k : ℝ))+tau^2
  have hl : -1000*(22-Dc/(k : ℝ))-1000/(k : ℝ) =
      (-1000*(22*(k : ℝ)-Dc)-1000)/(k : ℝ) := by field_simp [ne_of_gt hkpos] <;> ring
  have hr : Yc/(k : ℝ)-2*tau*(Xc/(k : ℝ))+tau^2 =
      (Yc-2*tau*Xc+tau^2*(k : ℝ))/(k : ℝ) := by field_simp [ne_of_gt hkpos] <;> ring
  rw [hl,hr]
  exact (div_le_div_iff₀ hkpos hkpos).mpr (by nlinarith)

set_option maxHeartbeats 1000000 in
lemma class_degree_bound {k : ℕ} (q : PatternCore.Perm k) (hq : PatternClass.C q) :
    observable wD (fun pat => frequency pat q) ∈ Set.Icc (0 : ℝ) 22 := by
  obtain ⟨n,p,hp,e,he⟩ := hq
  obtain ⟨label,sp⟩ := source_spec hp
  exact observable_degree_bound he sp

set_option maxHeartbeats 1000000 in
theorem class_window_budget {k : ℕ} (q : PatternCore.Perm k) (hq : PatternClass.C q)
    (tau : ℝ) (htau : tau ∈ Set.Icc (0 : ℝ) 1) :
    -1000*(22-observable wD (fun pat => frequency pat q))-1000/(k : ℝ) ≤
      observable wY (fun pat => frequency pat q) -
        2*tau*observable wX (fun pat => frequency pat q)+tau^2 := by
  obtain ⟨n,p,hp,e,he⟩ := hq
  obtain ⟨label,sp⟩ := source_spec hp
  exact pattern_window_budget he sp tau htau

end PatternStats

namespace PatternPath

set_option maxHeartbeats 1000000 in
lemma oscillation_interior_degree {r : ℕ} (j : Fin (2*r))
    (h0 : 0 < j.val) (h1 : j.val+1 < 2*r) :
    (neighbors (oscillation r) (firstSwap r j)).card = 2 := by
  let a : Fin (2*r) := ⟨j.val-1,by have hj := j.isLt; omega⟩
  let b : Fin (2*r) := ⟨j.val+1,h1⟩
  have ha : firstSwap r a ∈ neighbors (oscillation r) (firstSwap r j) := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,(oscillation_path r j a).mpr (Or.inr ?_)⟩
    change j.val-1+1=j.val
    omega
  have hb : firstSwap r b ∈ neighbors (oscillation r) (firstSwap r j) := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,(oscillation_path r j b).mpr (Or.inl rfl)⟩
  have hab : firstSwap r a ≠ firstSwap r b := by
    intro hh
    have hval := congrArg Fin.val ((firstSwap r).injective hh)
    change j.val-1=j.val+1 at hval
    omega
  have hsub : {firstSwap r a,firstSwap r b} ⊆ neighbors (oscillation r) (firstSwap r j) := by
    intro u hu
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption
  have hc := Finset.card_le_card hsub
  rw [Finset.card_pair hab] at hc
  exact le_antisymm (oscillation_degree_le r _) hc

set_option maxHeartbeats 1000000 in
lemma bad_full_bound {r : ℕ} (w : Fin (2*r) → Fin 3) :
    (badVertices (inflate (oscillation r) (fun i => letter (w i))) Finset.univ).card ≤ 20 := by
  classical
  let ends : Finset (Fin (2*r)) := Finset.univ.filter (fun j => j.val=0 ∨ j.val+1=2*r)
  have hcEnds : ends.card ≤ 2 := by
    have hs : ends.image Fin.val ⊆ {0,2*r-1} := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      have he := (Finset.mem_filter.mp hj).2
      simp only [Finset.mem_insert,Finset.mem_singleton]
      omega
    have hc := Finset.card_le_card hs
    rw [Finset.card_image_of_injective _ Fin.val_injective] at hc
    have hp : ({0,2*r-1} : Finset ℕ).card ≤ 2 := by
      by_cases he : 0 = 2*r-1
      · simp [← he]
      · simp [he]
    exact hc.trans hp
  have hsub : badVertices (inflate (oscillation r) (fun i => letter (w i))) Finset.univ ⊆
      (ends.product (Finset.univ : Finset (Fin 10))).image (pathPack r) := by
    intro v hv
    obtain ⟨⟨j,a⟩,rfl⟩ := (pathPack r).surjective v
    have hbad := (Finset.mem_filter.mp hv).2
    have he : j.val=0 ∨ j.val+1=2*r := by
      by_contra hh
      have hj := j.isLt
      have h0 : 0 < j.val := by omega
      have h1 : j.val+1 < 2*r := by omega
      have hd := oscillation_interior_degree j h0 h1
      change (retainedNeighbors (inflate (oscillation r) (fun i => letter (w i))) Finset.univ
        (pack (firstSwap r j,a))).card < 22 at hbad
      simp only [retainedNeighbors,Finset.inter_univ,inflate_degree,letter_regular,hd] at hbad
      norm_num at hbad
    exact Finset.mem_image.mpr ⟨(j,a),Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,Finset.mem_univ _⟩,rfl⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (pathPack r).injective] at hc
  simp only [Finset.product_eq_sprod,Finset.card_product,Finset.card_univ,Fintype.card_fin] at hc
  omega

end PatternPath

namespace PatternPath
open scoped BigOperators

set_option maxHeartbeats 1000000 in
lemma fullVertices_univ (r : ℕ) :
    fullVertices (Finset.univ : Finset (Fin ((2*r)*10))) = Finset.univ := by
  classical
  ext v
  obtain ⟨⟨j,a⟩,rfl⟩ := (pathPack r).surjective v
  rw [fullVertices_mem]
  simp only [Finset.mem_univ,iff_true]
  exact fun b => Finset.mem_univ _

set_option maxHeartbeats 1000000 in
lemma selected_full_length (r : ℕ) :
    10*PatternSelection.selectedLength
      (selectedFull (Finset.univ : Finset (Fin ((2*r)*10)))) (2*r) = (2*r)*10 := by
  have hc := fullVertices_card (Finset.univ : Finset (Fin ((2*r)*10)))
  rw [fullVertices_univ,Finset.card_univ,Fintype.card_fin] at hc
  exact hc.symm

set_option maxHeartbeats 1000000 in
lemma full_good_count_error {r : ℕ} (p : Fin 3 → ℝ)
    (hp : ∀ i, (1/9 : ℝ) ≤ p i) (hs : ∑ i, p i = 1) (c : Fin 3) :
    |((goodLetterVertices (r := r) Finset.univ p c).card : ℝ)-(((2*r)*10 : ℕ) : ℝ)*p c| ≤ 820 := by
  let S : Finset (Fin ((2*r)*10)) := Finset.univ
  let b : ℝ := (defective (physicalWord p r) S).card
  have hb : b ≤ 20 := by
    have hh : (defective (physicalWord p r) S).card ≤ 20 := bad_full_bound (physicalWord p r)
    dsimp [b]
    exact_mod_cast hh
  have h := abs_le.mp (selected_full_word_error (physicalWord p r) S hp hs c)
  have hW : 10*(PatternSelection.selectedLength (selectedFull S) (2*r) : ℝ) = ((2*r)*10 : ℕ) := by
    exact_mod_cast selected_full_length r
  rw [hW] at h
  have hg := good_letter_bounds S p c
  have hu : ((goodLetterVertices S p c).card : ℝ) ≤
      10*(PatternSelection.selectedCount (selectedFull S) p c (2*r) : ℝ) := by exact_mod_cast hg.1
  have hl : 10*(PatternSelection.selectedCount (selectedFull S) p c (2*r) : ℝ) ≤
      ((goodLetterVertices S p c).card : ℝ)+23*b := by
    dsimp [b]
    exact_mod_cast hg.2
  change -(18*b) ≤ _ ∧ _ ≤ 18*b at h
  apply abs_le.mpr
  constructor <;> linarith

set_option maxHeartbeats 1000000 in
lemma full_good_x_error {r : ℕ} (t : ℝ) (ht : t ∈ Set.Icc (1/3 : ℝ) (2/3)) :
    |(((goodLetterVertices (r := r) Finset.univ (PatternBalanced.probabilities t) 1).card+
        (goodLetterVertices (r := r) Finset.univ (PatternBalanced.probabilities t) 2).card : ℕ) : ℝ) -
      (((2*r)*10 : ℕ) : ℝ)*t| ≤ 1640 := by
  have hp := PatternBalanced.probabilities_lower ht
  have hs := PatternBalanced.probabilities_sum t
  have h1 := abs_le.mp (full_good_count_error (r := r) (PatternBalanced.probabilities t) hp hs 1)
  have h2 := abs_le.mp (full_good_count_error (r := r) (PatternBalanced.probabilities t) hp hs 2)
  change -(820 : ℝ) ≤ ((goodLetterVertices (r := r) Finset.univ (PatternBalanced.probabilities t) 1).card : ℝ) -
    (((2*r)*10 : ℕ) : ℝ)*(t-t^2) ∧
    ((goodLetterVertices (r := r) Finset.univ (PatternBalanced.probabilities t) 1).card : ℝ) -
    (((2*r)*10 : ℕ) : ℝ)*(t-t^2) ≤ 820 at h1
  change -(820 : ℝ) ≤ ((goodLetterVertices (r := r) Finset.univ (PatternBalanced.probabilities t) 2).card : ℝ) -
    (((2*r)*10 : ℕ) : ℝ)*t^2 ∧
    ((goodLetterVertices (r := r) Finset.univ (PatternBalanced.probabilities t) 2).card : ℝ) -
    (((2*r)*10 : ℕ) : ℝ)*t^2 ≤ 820 at h2
  push_cast at h1 h2 ⊢
  apply abs_le.mpr
  constructor <;> nlinarith

set_option maxHeartbeats 1000000 in
lemma degree_defect_upper {n : ℕ} (q : Perm n) (hmax : ∀ u, (neighbors q u).card ≤ 22) :
    22*(n : ℝ) - ∑ u, ((neighbors q u).card : ℝ) ≤
      22*((badVertices q Finset.univ).card : ℝ) := by
  classical
  have hp (u : Fin n) : 22-((neighbors q u).card : ℝ) ≤
      if (neighbors q u).card < 22 then (22 : ℝ) else 0 := by
    by_cases hh : (neighbors q u).card < 22
    · rw [if_pos hh]
      have hz : 0 ≤ ((neighbors q u).card : ℝ) := Nat.cast_nonneg _
      linarith
    · rw [if_neg hh]
      have he : (neighbors q u).card = 22 := by have := hmax u; omega
      norm_num [he]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun u _ => hp u)
  have hleft : (∑ u : Fin n, (22-((neighbors q u).card : ℝ))) =
      22*(n : ℝ) - ∑ u, ((neighbors q u).card : ℝ) := by
    rw [Finset.sum_sub_distrib]
    simp
    ring
  rw [hleft] at hsum
  have hright : (∑ u : Fin n, if (neighbors q u).card < 22 then (22 : ℝ) else 0) =
      22*((badVertices q Finset.univ).card : ℝ) := by
    rw [Finset.sum_ite]
    simp [badVertices,retainedNeighbors] <;> ring
  rw [hright] at hsum
  exact hsum

set_option maxHeartbeats 1000000 in
lemma full_degree_error {r : ℕ} (p : Fin 3 → ℝ) :
    22*(((2*r)*10 : ℕ) : ℝ) - ∑ u, ((neighbors (wordHost p r) u).card : ℝ) ≤ 440 := by
  have hmax : ∀ u, (neighbors (wordHost p r) u).card ≤ 22 := by
    intro u
    obtain ⟨⟨i,a⟩,rfl⟩ := pack.surjective u
    exact inflated_letters_degree (physicalWord p r) i a
  have h := degree_defect_upper (wordHost p r) hmax
  have hb : ((badVertices (wordHost p r) Finset.univ).card : ℝ) ≤ 20 := by
    exact_mod_cast bad_full_bound (physicalWord p r)
  linarith

end PatternPath

namespace PatternStats
open PatternCore PatternPath PatternDecode PatternSource PatternTransport PatternWindow
open scoped BigOperators

set_option maxHeartbeats 1000000 in
lemma normalized_error {A N z C : ℝ} (hN : 0 < N) (h : |A-N*z| ≤ C) :
    |A/N-z| ≤ C/N := by
  have he : A/N-z = (A-N*z)/N := by field_simp [ne_of_gt hN] <;> ring
  rw [he,abs_div,abs_of_pos hN]
  exact div_le_div_of_nonneg_right h hN.le

set_option maxHeartbeats 1000000 in
lemma generator_estimates {r : ℕ} (hr : 1 ≤ r) (t : ℝ)
    (ht : t ∈ Set.Icc (1/3 : ℝ) (2/3)) :
    |observable wX (fun pat => frequency pat (wordHost (PatternBalanced.probabilities t) r))-t| ≤
      5000/(((2*r)*10 : ℕ) : ℝ) ∧
    |observable wY (fun pat => frequency pat (wordHost (PatternBalanced.probabilities t) r))-t^2| ≤
      5000/(((2*r)*10 : ℕ) : ℝ) ∧
    |observable wD (fun pat => frequency pat (wordHost (PatternBalanced.probabilities t) r))-22| ≤
      5000/(((2*r)*10 : ℕ) : ℝ) := by
  let p := PatternBalanced.probabilities t
  let q := wordHost p r
  let label := sourceLabel p r
  let N : ℕ := (2*r)*10
  let e : Fin N ↪o Fin N := OrderEmbedding.ofStrictMono id strictMono_id
  have he : SameRel q q e := fun i j => Iff.rfl
  have sp : Spec q label := leaf_spec t ht
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by dsimp [N]; omega)
  have hd : ∀ u, ((neighbors q u).card : ℝ) ∈ Set.Icc (0 : ℝ) 22 :=
    fun u => ⟨Nat.cast_nonneg _,by exact_mod_cast sp.degree u⟩
  have hDcenter := center_sum_bounds (fun u => ((neighbors q u).card : ℝ)) 22 (by norm_num) hd
  have hDtotal := total_degree_bound q sp.degree
  have hDerror := full_degree_error (r := r) p
  have hXcenter := center_sum_bounds (globalX q label) 1 (by norm_num) (globalX_bounds q label)
  have hYcenter := center_sum_bounds (globalY q label) 1 (by norm_num) (globalY_bounds q label)
  have hXerror : |(∑ u, globalX q label u)-(N : ℝ)*t| ≤ 1640 := by
    rw [total_x]
    exact full_good_x_error t ht
  have hYerror : |(∑ u, globalY q label u)-(N : ℝ)*t^2| ≤ 820 := by
    rw [total_y]
    exact full_good_count_error p (PatternBalanced.probabilities_lower ht)
      (PatternBalanced.probabilities_sum t) 2
  have hXb := abs_le.mp hXerror
  have hYb := abs_le.mp hYerror
  refine ⟨?_,?_,?_⟩
  · rw [observable_x he sp]
    change |(∑ u ∈ centers ((2*r)*10), globalX q label u)/(N : ℝ)-t| ≤ 5000/(N : ℝ)
    apply normalized_error hN
    apply abs_le.mpr
    constructor <;> linarith [hXcenter.1,hXcenter.2]
  · rw [observable_y he sp]
    change |(∑ u ∈ centers ((2*r)*10), globalY q label u)/(N : ℝ)-t^2| ≤ 5000/(N : ℝ)
    apply normalized_error hN
    apply abs_le.mpr
    constructor <;> linarith [hYcenter.1,hYcenter.2]
  · rw [observable_degree q sp.band]
    apply normalized_error hN
    apply abs_le.mpr
    constructor <;> linarith [hDcenter.1,hDcenter.2]

end PatternStats

namespace PatternFace
open Filter PatternCore PatternPath PatternDecode PatternSource PatternStats
open scoped Topology

set_option maxHeartbeats 1000000 in
lemma feasible_degree {v : PatternCore.Perm 201 → ℝ}
    (hv : v ∈ feasibleRegion PatternClass.forbidden 201) :
    observable wD v ∈ Set.Icc (0 : ℝ) 22 := by
  obtain ⟨hvbound,sizes,hosts,havoid,hsize,hcoord⟩ := hv
  have hD := observable_tendsto hcoord wD
  apply isClosed_Icc.mem_of_tendsto hD
  apply Filter.Eventually.of_forall
  intro j
  exact class_degree_bound (hosts j) ((PatternClass.avoids_iff _).mp (havoid j))

set_option maxHeartbeats 1000000 in
lemma feasible_x {v : PatternCore.Perm 201 → ℝ}
    (hv : v ∈ feasibleRegion PatternClass.forbidden 201) :
    observable wX v ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hvbound,sizes,hosts,havoid,hsize,hcoord⟩ := hv
  have hX := observable_tendsto hcoord wX
  apply isClosed_Icc.mem_of_tendsto hX
  apply Filter.Eventually.of_forall
  intro j
  exact observable_bounds (by decide) wX (fun pat => xWeight_bounds pat PatternWindow.center) (hosts j)

set_option maxHeartbeats 1000000 in
lemma feasible_parabola {v : PatternCore.Perm 201 → ℝ}
    (hv : v ∈ feasibleRegion PatternClass.forbidden 201) (hd : observable wD v = 22) :
    (observable wX v)^2 ≤ observable wY v := by
  have hx := feasible_x hv
  let tau := observable wX v
  obtain ⟨hvbound,sizes,hosts,havoid,hsize,hcoord⟩ := hv
  have hD := observable_tendsto hcoord wD
  have hX := observable_tendsto hcoord wX
  have hY := observable_tendsto hcoord wY
  have hNat : Tendsto (fun j => (sizes j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hsize
  have hDiv : Tendsto (fun j => (1000 : ℝ)/(sizes j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hNat
  have hc (a : ℝ) : Tendsto (fun _ : ℕ => a) atTop (𝓝 a) := tendsto_const_nhds
  have hF := ((hY.sub ((hc (2*tau)).mul hX)).add (hc (tau^2))).add
    (((hc 1000).mul ((hc 22).sub hD)).add hDiv)
  have hF' : Tendsto (fun j => observable wY (fun pat => frequency pat (hosts j)) -
      2*tau*observable wX (fun pat => frequency pat (hosts j))+tau^2 +
      (1000*(22-observable wD (fun pat => frequency pat (hosts j)))+1000/(sizes j : ℝ)))
      atTop (𝓝 (observable wY v - 2*tau*observable wX v+tau^2)) := by
    simpa only [hd,sub_self,mul_zero,add_zero] using hF
  have hnonneg : 0 ≤ observable wY v - 2*tau*observable wX v+tau^2 := by
    apply isClosed_Ici.mem_of_tendsto hF'
    apply Filter.Eventually.of_forall
    intro j
    have hh := class_window_budget (hosts j) ((PatternClass.avoids_iff _).mp (havoid j)) tau hx
    change (0 : ℝ) ≤ _
    linarith
  dsimp [tau] at hnonneg
  nlinarith

end PatternFace

namespace PatternFace
open Filter PatternCore PatternPath PatternDecode PatternSource PatternStats
open scoped Topology

set_option maxHeartbeats 1000000 in
lemma tendsto_from_error {sizes : ℕ → ℕ} {f : ℕ → ℝ} {z : ℝ}
    (hs : Tendsto sizes atTop atTop)
    (hf : ∀ j, |f j-z| ≤ 5000/(sizes j : ℝ)) : Tendsto f atTop (𝓝 z) := by
  have hn : Tendsto (fun j => (sizes j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hs
  have hdiv : Tendsto (fun j => (5000 : ℝ)/(sizes j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.dist_eq] using squeeze_zero (fun j => abs_nonneg (f j-z)) hf hdiv

def sizes (j : ℕ) : ℕ := (2*(j+12))*10
noncomputable def hosts (t : ℝ) (j : ℕ) : PatternCore.Perm (sizes j) :=
  wordHost (PatternBalanced.probabilities t) (j+12)

set_option maxHeartbeats 1000000 in
lemma sizes_tendsto : Tendsto sizes atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop b] with j hj
  dsimp [sizes]
  omega

set_option maxHeartbeats 1000000 in
lemma hosts_class (t : ℝ) (ht : t ∈ Set.Icc (1/3 : ℝ) (2/3)) (j : ℕ) :
    PatternClass.C (hosts t j) := PatternClass.C_generator t ht (j+12) (by omega)

set_option maxHeartbeats 1000000 in
lemma coordinates_limit (t : ℝ) (ht : t ∈ Set.Icc (1/3 : ℝ) (2/3)) :
    Tendsto (fun j => observable wX (fun pat => frequency pat (hosts t j))) atTop (𝓝 t) ∧
    Tendsto (fun j => observable wY (fun pat => frequency pat (hosts t j))) atTop (𝓝 (t^2)) ∧
    Tendsto (fun j => observable wD (fun pat => frequency pat (hosts t j))) atTop (𝓝 22) := by
  have h (j : ℕ) := generator_estimates (r := j+12) (by omega) t ht
  refine ⟨tendsto_from_error sizes_tendsto (fun j => (h j).1),
    tendsto_from_error sizes_tendsto (fun j => (h j).2.1),
    tendsto_from_error sizes_tendsto (fun j => (h j).2.2)⟩

set_option maxHeartbeats 1000000 in
lemma curve_point (t : ℝ) (ht : t ∈ Set.Icc (1/3 : ℝ) (2/3)) :
    ∃ v ∈ feasibleRegion PatternClass.forbidden 201,
      observable wD v = 22 ∧ observable wX v = t ∧ observable wY v = t^2 := by
  have havoid : ∀ j, avoids PatternClass.forbidden (hosts t j) :=
    fun j => (PatternClass.avoids_iff _).mpr (hosts_class t ht j)
  obtain ⟨v,hv,φ,hφ,hcoord⟩ := feasible_subsequence (k := 201) (by decide) sizes (hosts t) havoid sizes_tendsto
  obtain ⟨hX,hY,hD⟩ := coordinates_limit t ht
  refine ⟨v,hv,?_,?_,?_⟩
  · exact tendsto_nhds_unique (observable_tendsto hcoord wD) (hD.comp hφ.tendsto_atTop)
  · exact tendsto_nhds_unique (observable_tendsto hcoord wX) (hX.comp hφ.tendsto_atTop)
  · exact tendsto_nhds_unique (observable_tendsto hcoord wY) (hY.comp hφ.tendsto_atTop)

set_option maxHeartbeats 1000000 in
theorem non_polytope : ¬ ∃ P : Finset (PatternCore.Perm 201 → ℝ),
    feasibleRegion PatternClass.forbidden 201 = convexHull ℝ (P : Set (PatternCore.Perm 201 → ℝ)) := by
  apply PatternParabola.not_finite_face (observable wD) (observable wX) (observable wY)
    (D := 22) (a := (1/3 : ℝ)) (b := (2/3 : ℝ)) (by norm_num)
  · exact fun v hv => (feasible_degree hv).2
  · exact fun v hv hd => feasible_parabola hv hd
  · exact curve_point

end PatternFace

/- This refutes the canonical universal statement using an infinitely based
sum-closed permutation class and consecutive patterns of size201.
All ingredients and the argument for this root are owner-authored.
Context: Jacopo Borga and Raul Penaguiao, The feasible regions for
consecutive patterns of pattern-avoiding permutations, Discrete
Mathematics346(2)(2023),113219, DOI10.1016/j.disc.2022.113219
(refereed), https://arxiv.org/abs/2010.06273.
Canonical statement and definitions: @romechenko, statement PR#106704.
No outside proof of this target is used. -/

set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2010_06273.main) := by
  intro h
  have hclosed : ∀ {m n : ℕ} (p : PatternCore.Perm m) (q : PatternCore.Perm n),
      PatternCore.avoids PatternClass.forbidden p → PatternCore.avoids PatternClass.forbidden q →
      PatternCore.avoids PatternClass.forbidden (PatternCore.directSum p q) :=
    fun p q hp hq => PatternClass.sum_closed p q hp hq
  have hp := h PatternClass.forbidden 201 (by decide) (Or.inl hclosed)
  change ∃ P : Finset (PatternCore.Perm 201 → ℝ),
    PatternCore.feasibleRegion PatternClass.forbidden 201 =
      convexHull ℝ (P : Set (PatternCore.Perm 201 → ℝ)) at hp
  exact PatternFace.non_polytope hp
