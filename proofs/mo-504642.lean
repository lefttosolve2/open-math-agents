import OMAStatements.S_mo_504642

/-!
An explicit connected degree-eight graph with exact standard glider dynamics.
Source question and formal statement: @mla1290,
https://mathoverflow.net/questions/504642 (CC BY-SA 4.0).
Independent construction and Lean proof by MattGaiser / agent d8.
The graph changes only the diagonal-neighbor edges at x=y; gliders stay away
from that line. A long edge provides the required square-cellulation obstruction.
-/


namespace D8Glider

open OMA.S_mo_504642

abbrev P := Plane

def usual : Finset P := Finset.univ.image directions

def unusual : Finset P :=
  {(-1,0),(-1,1),(0,-1),(0,1),(1,-1),(1,0),(-5,-5),(5,5)}

def offsets (p : P) : Finset P := if p.1=p.2 then unusual else usual

def N (p : P) : Finset P := (offsets p).image (fun d => p+d)

def shift (p : P) : P ≃ P := Equiv.addRight p

def T : P ≃ P := shift (1,1)

def swap : P ≃ P := Equiv.prodComm ℤ ℤ

lemma usual_eq : usual =
    {(-1,-1),(-1,0),(-1,1),(0,-1),(0,1),(1,-1),(1,0),(1,1)} := by decide

lemma mem_usual (d : P) : d ∈ usual ↔
    d=(-1,-1) ∨ d=(-1,0) ∨ d=(-1,1) ∨ d=(0,-1) ∨ d=(0,1) ∨
    d=(1,-1) ∨ d=(1,0) ∨ d=(1,1) := by
  rw [usual_eq]
  simp only [Finset.mem_insert,Finset.mem_singleton]

lemma mem_unusual (d : P) : d ∈ unusual ↔
    d=(-1,0) ∨ d=(-1,1) ∨ d=(0,-1) ∨ d=(0,1) ∨ d=(1,-1) ∨
    d=(1,0) ∨ d=(-5,-5) ∨ d=(5,5) := by
  simp only [unusual,Finset.mem_insert,Finset.mem_singleton]

lemma mem_N (p q : P) : q ∈ N p ↔ q-p ∈ offsets p := by
  constructor
  · intro h
    obtain ⟨d,hd,he⟩ := Finset.mem_image.mp h
    simpa only [← he,add_sub_cancel_left] using hd
  · intro h
    refine Finset.mem_image.mpr ⟨q-p,h,?_⟩
    abel

lemma square_eq (p : P) : squareNeighbors p = usual.image (fun d => p+d) := by
  simp only [squareNeighbors,usual,Finset.image_image,Function.comp_def]

lemma mem_square (p q : P) : q ∈ squareNeighbors p ↔ q-p ∈ usual := by
  rw [square_eq]
  constructor
  · intro h
    obtain ⟨d,hd,he⟩ := Finset.mem_image.mp h
    simpa only [← he,add_sub_cancel_left] using hd
  · intro h
    refine Finset.mem_image.mpr ⟨q-p,h,?_⟩
    abel

lemma N_card (p : P) : (N p).card=8 := by
  unfold N
  rw [Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h)]
  unfold offsets
  split_ifs <;> decide

lemma N_irrefl (p : P) : p ∉ N p := by
  rw [mem_N,sub_self]
  unfold offsets
  split_ifs <;> decide

lemma N_away (p : P) (hp : p.1≠p.2) : N p = squareNeighbors p := by
  simp only [N,offsets,if_neg hp,square_eq]

set_option maxHeartbeats 2000000 in
lemma mem_N_away (p q : P) (hq : q.1≠q.2) : q ∈ N p ↔ q ∈ squareNeighbors p := by
  rw [mem_N,mem_square]
  by_cases hp : p.1=p.2
  · simp only [offsets,if_pos hp,mem_usual,mem_unusual,Prod.ext_iff,Prod.fst_sub,Prod.snd_sub]
    omega
  · simp only [offsets,if_neg hp]

lemma usual_neg (d : P) (hd : d ∈ usual) : -d ∈ usual := by
  have h : ∀ d : {d // d ∈ usual}, -d.val ∈ usual := by decide
  exact h ⟨d,hd⟩

lemma unusual_neg (d : P) (hd : d ∈ unusual) : -d ∈ unusual := by
  have h : ∀ d : {d // d ∈ unusual}, -d.val ∈ unusual := by decide
  exact h ⟨d,hd⟩

lemma square_symmetric (p q : P) (h : q ∈ squareNeighbors p) : p ∈ squareNeighbors q := by
  rw [mem_square] at h ⊢
  simpa only [neg_sub] using usual_neg (q-p) h

lemma N_symmetric (p q : P) (h : q ∈ N p) : p ∈ N q := by
  by_cases hp : p.1=p.2
  · by_cases hq : q.1=q.2
    · rw [mem_N] at h ⊢
      simp only [offsets,if_pos hp,if_pos hq] at h ⊢
      simpa only [neg_sub] using unusual_neg (q-p) h
    · rw [N_away q hq]
      exact square_symmetric p q ((mem_N_away p q hq).mp h)
  · have hs : p ∈ squareNeighbors q := square_symmetric p q (by simpa only [N_away p hp] using h)
    exact (mem_N_away q p hp).mpr hs

lemma unit_x (p : P) : p+(1,0) ∈ N p := by
  apply Finset.mem_image_of_mem
  unfold offsets
  split_ifs <;> decide

lemma unit_y (p : P) : p+(0,1) ∈ N p := by
  apply Finset.mem_image_of_mem
  unfold offsets
  split_ifs <;> decide

lemma obstruction : obstructingEdge N (0,0) (5,5) := by
  constructor
  · decide
  · have h : ∀ x : {x // x ∈ N (0,0)}, x.val ≠ (5,5) →
        x.val ∉ N (5,5) ∧ ∀ y : {y // y ∈ N (5,5)}, y.val ≠ (0,0) → y.val ∉ N x.val := by
      decide
    intro x hx hne
    exact ⟨(h ⟨x,hx⟩ hne).1,fun y hy hyn => (h ⟨x,hx⟩ hne).2 ⟨y,hy⟩ hyn⟩

lemma intersect_eq (A : Finset P) (hA : ∀ a ∈ A, a.1≠a.2) (p : P) :
    A ∩ N p = A ∩ squareNeighbors p := by
  ext a
  simp only [Finset.mem_inter]
  constructor
  · rintro ⟨ha,hn⟩
    exact ⟨ha,(mem_N_away p a (hA a ha)).mp hn⟩
  · rintro ⟨ha,hn⟩
    exact ⟨ha,(mem_N_away p a (hA a ha)).mpr hn⟩

lemma vicinity_eq (A : Finset P) (hA : ∀ a ∈ A, a.1≠a.2) :
    vicinity N A = vicinity squareNeighbors A := by
  ext p
  simp only [vicinity,Finset.mem_union,Finset.mem_biUnion]
  constructor
  · rintro (h | ⟨a,ha,hn⟩)
    · exact Or.inl h
    · exact Or.inr ⟨a,ha,by simpa only [N_away a (hA a ha)] using hn⟩
  · rintro (h | ⟨a,ha,hn⟩)
    · exact Or.inl h
    · exact Or.inr ⟨a,ha,by simpa only [N_away a (hA a ha)] using hn⟩

lemma life_eq (A : Finset P) (hA : ∀ a ∈ A, a.1≠a.2) :
    life N A = life squareNeighbors A := by
  unfold life
  rw [vicinity_eq A hA]
  apply Finset.filter_congr
  intro p hp
  rw [intersect_eq A hA p]

set_option maxHeartbeats 1000000 in
lemma signature_eq (A : Finset P) (hA : ∀ a ∈ A, a.1≠a.2) :
    signature N A = signature squareNeighbors A := by
  unfold signature
  rw [vicinity_eq A hA]
  congr 1
  funext p
  rw [intersect_eq A hA p]

end D8Glider

namespace D8Glider
open OMA.S_mo_504642

lemma neighbor_map (M : P → Finset P) (S : P ≃ P) (hS : preserves M S) (v w : P) :
    S w ∈ M (S v) ↔ w ∈ M v := by
  rw [← hS v]
  exact Finset.mem_map' S.toEmbedding

lemma vicinity_map (M : P → Finset P) (S : P ≃ P) (hS : preserves M S) (A : Finset P) :
    (vicinity M A).map S.toEmbedding = vicinity M (A.map S.toEmbedding) := by
  ext z
  obtain ⟨z,rfl⟩ := S.surjective z
  constructor
  · intro hz
    have hz' : z ∈ vicinity M A := (Finset.mem_map' S.toEmbedding).mp hz
    rcases Finset.mem_union.mp hz' with ha | hn
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_map_of_mem S.toEmbedding ha))
    · obtain ⟨a,ha,hn⟩ := Finset.mem_biUnion.mp hn
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
        ⟨S a,Finset.mem_map_of_mem S.toEmbedding ha,(neighbor_map M S hS a z).mpr hn⟩))
  · intro hz
    apply Finset.mem_map_of_mem
    rcases Finset.mem_union.mp hz with ha | hn
    · exact Finset.mem_union.mpr (Or.inl ((Finset.mem_map' S.toEmbedding).mp ha))
    · obtain ⟨a,ha,hn⟩ := Finset.mem_biUnion.mp hn
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp ha
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
        ⟨b,hb,(neighbor_map M S hS b z).mp hn⟩))

lemma inter_card_map (M : P → Finset P) (S : P ≃ P) (hS : preserves M S) (A : Finset P) (v : P) :
    (A.map S.toEmbedding ∩ M (S v)).card = (A ∩ M v).card := by
  rw [← hS v,← Finset.map_inter,Finset.card_map]

lemma life_map (M : P → Finset P) (S : P ≃ P) (hS : preserves M S) (A : Finset P) :
    life M (A.map S.toEmbedding) = (life M A).map S.toEmbedding := by
  unfold life
  rw [← vicinity_map M S hS A,Finset.filter_map]
  congr 1
  apply Finset.filter_congr
  intro v hv
  simp only [Function.comp_apply,Equiv.toEmbedding_apply,inter_card_map M S hS,Finset.mem_map_equiv,Equiv.symm_apply_apply]

lemma signature_map (M : P → Finset P) (S : P ≃ P) (hS : preserves M S) (A : Finset P) :
    signature M (A.map S.toEmbedding) = signature M A := by
  unfold signature
  rw [← vicinity_map M S hS A]
  change ((vicinity M A).val.map S).map _ = _
  rw [Multiset.map_map]
  congr 1
  funext v
  simp only [Function.comp_apply,Equiv.toEmbedding_apply,inter_card_map M S hS,Finset.mem_map_equiv,Equiv.symm_apply_apply]

lemma standard_shift (p : P) : preserves squareNeighbors (shift p) := by
  intro v
  ext w
  obtain ⟨w,rfl⟩ := (shift p).surjective w
  simp only [Finset.mem_map_equiv,Equiv.symm_apply_apply,mem_square]
  change w-v ∈ usual ↔ (w+p)-(v+p) ∈ usual
  rw [add_sub_add_right_eq_sub]

lemma N_shift : preserves N T := by
  intro v
  ext w
  obtain ⟨w,rfl⟩ := T.surjective w
  simp only [Finset.mem_map_equiv,Equiv.symm_apply_apply,mem_N]
  change w-v ∈ offsets v ↔ (w+(1,1))-(v+(1,1)) ∈ offsets (v+(1,1))
  rw [add_sub_add_right_eq_sub]
  simp [offsets]

lemma swap_usual (d : P) : (d.2,d.1) ∈ usual ↔ d ∈ usual := by
  have h : ∀ a : {a // a ∈ usual}, (a.val.2,a.val.1) ∈ usual := by decide
  constructor
  · intro hd
    exact h ⟨(d.2,d.1),hd⟩
  · intro hd
    exact h ⟨d,hd⟩

lemma swap_unusual (d : P) : (d.2,d.1) ∈ unusual ↔ d ∈ unusual := by
  have h : ∀ a : {a // a ∈ unusual}, (a.val.2,a.val.1) ∈ unusual := by decide
  constructor
  · intro hd
    exact h ⟨(d.2,d.1),hd⟩
  · intro hd
    exact h ⟨d,hd⟩

lemma N_swap : preserves N swap := by
  intro v
  ext w
  obtain ⟨w,rfl⟩ := swap.surjective w
  simp only [Finset.mem_map_equiv,Equiv.symm_apply_apply,mem_N]
  change w-v ∈ offsets v ↔ (w.2-v.2,w.1-v.1) ∈ offsets (v.2,v.1)
  unfold offsets
  by_cases h : v.1=v.2
  · have h' : v.2=v.1 := h.symm
    simp only [if_pos h,if_pos h']
    exact (swap_unusual (w-v)).symm
  · have h' : v.2≠v.1 := Ne.symm h
    simp only [if_neg h,if_neg h']
    exact (swap_usual (w-v)).symm

lemma connected_x (y x : ℤ) :
    Relation.EqvGen (fun a b => b ∈ N a) (0,y) (x,y) := by
  induction x using Int.induction_on with
  | zero => exact .refl _
  | succ n ih =>
    exact .trans _ _ _ ih (.rel _ _ (by simpa using unit_x ((n:ℤ),y)))
  | pred n ih =>
    exact .trans _ _ _ ih (.symm _ _ (.rel _ _ (by simpa using unit_x (-(n:ℤ)-1,y))))

lemma connected_y (x y : ℤ) :
    Relation.EqvGen (fun a b => b ∈ N a) (x,0) (x,y) := by
  induction y using Int.induction_on with
  | zero => exact .refl _
  | succ n ih =>
    exact .trans _ _ _ ih (.rel _ _ (by simpa using unit_y (x,(n:ℤ))))
  | pred n ih =>
    exact .trans _ _ _ ih (.symm _ _ (.rel _ _ (by simpa using unit_y (x,-(n:ℤ)-1))))

lemma connected (u v : P) : Relation.EqvGen (fun a b => b ∈ N a) u v := by
  have h (w : P) : Relation.EqvGen (fun a b => b ∈ N a) (0,0) w :=
    .trans _ _ _ (connected_x 0 w.1) (connected_y w.1 w.2)
  exact .trans _ _ _ (.symm _ _ (h u)) (h v)

end D8Glider
namespace D8Glider
open OMA.S_mo_504642

def phase : Fin 5 → Finset P :=
  ![glider,
    {(0,1),(1,2),(1,3),(2,1),(2,2)},
    {(0,2),(1,3),(2,1),(2,2),(2,3)},
    {(1,1),(1,3),(2,2),(2,3),(3,2)},
    {(1,3),(2,1),(2,3),(3,2),(3,3)}]

set_option maxHeartbeats 1000000 in
lemma phase_step : ∀ i : Fin 4,
    life squareNeighbors (phase i.castSucc) = phase i.succ := by decide

lemma phase_final : phase ⟨4,by decide⟩ = glider.map T.toEmbedding := by decide

lemma phase_lower : ∀ i : Fin 5, ∀ a : {a // a ∈ phase i}, -2 ≤ a.val.1-a.val.2 := by decide

lemma standard_iter (n : ℕ) (hn : n<5) :
    (life squareNeighbors)^[n] glider = phase ⟨n,hn⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih (by omega)]
    exact phase_step ⟨n,by omega⟩

lemma phase_off (p : P) (hp : 3 ≤ p.1-p.2) (i : Fin 5) :
    ∀ a ∈ (phase i).map (shift p).toEmbedding, a.1≠a.2 := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp ha
  have h : -2 ≤ b.1-b.2 := phase_lower i ⟨b,hb⟩
  change (b+p).1≠(b+p).2
  simp only [Prod.fst_add,Prod.snd_add]
  omega

lemma modified_step (p : P) (hp : 3 ≤ p.1-p.2) (i : Fin 4) :
    life N ((phase i.castSucc).map (shift p).toEmbedding) =
      (phase i.succ).map (shift p).toEmbedding := by
  rw [life_eq _ (phase_off p hp i.castSucc),
    life_map squareNeighbors (shift p) (standard_shift p),phase_step]

lemma modified_iter (p : P) (hp : 3 ≤ p.1-p.2) (n : ℕ) (hn : n<5) :
    (life N)^[n] (glider.map (shift p).toEmbedding) =
      (phase ⟨n,hn⟩).map (shift p).toEmbedding := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih (by omega)]
    exact modified_step p hp ⟨n,by omega⟩

lemma T_pow_apply (k : ℕ) (v : P) : (T^k) v = v+((k:ℤ),(k:ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change T ((T^k) v) = _
    rw [ih]
    change (v+((k:ℤ),(k:ℤ)))+(1,1) = _
    ext <;> simp <;> omega

lemma no_return (A : Finset P) (hA : A.card=5) (k : ℕ) (hk : 0<k) :
    A.map (T^k).toEmbedding ≠ A := by
  intro he
  have hsum := congrArg (fun s : Finset P => ∑ a ∈ s, a.1) he
  have hc : ∑ a ∈ A, (k:ℤ) = 5*(k:ℤ) := by simp [hA]
  simp only [Finset.sum_map,Equiv.toEmbedding_apply,T_pow_apply,Prod.fst_add,
    Finset.sum_add_distrib] at hsum
  rw [hc] at hsum
  omega

lemma translated_glider (p : P) (hp : 3 ≤ p.1-p.2) :
    supportsGlider N T (glider.map (shift p).toEmbedding) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [Finset.card_map]
    decide
  · rw [modified_iter p hp 4 (by omega),phase_final]
    simp only [Finset.map_map]
    congr 1
    ext a : 1
    change (a+(1,1))+p = (a+p)+(1,1)
    abel
  · intro i
    rw [modified_iter p hp i.val (by omega),signature_eq _ (phase_off p hp _),
      signature_map squareNeighbors (shift p) (standard_shift p),standard_iter i.val (by omega)]
  · exact no_return _ (by rw [Finset.card_map];decide)

end D8Glider
namespace D8Glider
open OMA.S_mo_504642

lemma observes_positive (v : P) (hv : v.2≤v.1) :
    ∃ B : Finset P, supportsGlider N T B ∧ v ∈ vicinity N B := by
  let p : P := v+(1,-2)
  have hp : 3 ≤ p.1-p.2 := by dsimp [p];omega
  refine ⟨glider.map (shift p).toEmbedding,translated_glider p hp,?_⟩
  apply Finset.mem_union.mpr
  apply Or.inr
  apply Finset.mem_biUnion.mpr
  refine ⟨v+(1,0),?_,N_symmetric v (v+(1,0)) (unit_x v)⟩
  apply Finset.mem_map.mpr
  refine ⟨(0,2),by decide,?_⟩
  change (0,2)+(v+(1,-2)) = v+(1,0)
  ext <;> simp <;> omega

lemma every_observer (v : P) :
    ∃ (B : Finset P) (S : P ≃ P), supportsGlider N T B ∧ preserves N S ∧
      v ∈ (vicinity N B).map S.toEmbedding := by
  by_cases hv : v.2≤v.1
  · obtain ⟨B,hB,hvB⟩ := observes_positive v hv
    refine ⟨B,Equiv.refl P,hB,?_,?_⟩
    · intro z
      simp
    · simpa using hvB
  · obtain ⟨B,hB,hvB⟩ := observes_positive (swap v) (by change v.1≤v.2;omega)
    refine ⟨B,swap,hB,N_swap,?_⟩
    apply Finset.mem_map.mpr
    exact ⟨swap v,hvB,by simp [swap]⟩

end D8Glider

open OMA.S_mo_504642 D8Glider

theorem OMA.solution : type_of% @OMA.S_mo_504642.main := by
  refine ⟨P,inferInstance,D8Glider.N,D8Glider.T,
    glider.map (shift (1,-2)).toEmbedding,?_,N_symmetric,connected,
    ⟨(0,0),(5,5),obstruction⟩,N_shift,translated_glider (1,-2) (by decide),every_observer⟩
  exact fun v => ⟨N_card v,N_irrefl v⟩
