import OMAStatements.S_mo_219947

/-!
Exact finite product-set table, from explicit distinct representatives and
kernel-checked coverage. Credits: @Genbox statement #84665; asad, MO219947.
The general counting and distribution questions are outside this finite target.
-/

namespace Product219947
open OMA.S_mo_219947


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma image_card_certificate {α : Type} [DecidableEq α] (s : Finset α)
    (f : α → ℕ) (ws : List α)
    (hw : ∀ a ∈ ws,a ∈ s) (hnd : (ws.map f).Nodup)
    (hcover : ∀ a ∈ s,f a ∈ ws.map f) : (s.image f).card=ws.length := by
  have he : s.image f=(ws.map f).toFinset := by
    ext n
    rw [Finset.mem_image,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact List.mem_map.mp (hcover a ha)
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a,hw a ha,rfl⟩
  rw [he,List.toFinset_card_of_nodup hnd,List.length_map]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma prod_card_certificate (p q : ℕ) (ws : List (ℕ × ℕ))
    (hw : ∀ ab ∈ ws,0 < ab.1 ∧ ab.1 < p ∧ 0 < ab.2 ∧ ab.2 < q)
    (hnd : (ws.map (fun ab => ab.1*ab.2)).Nodup)
    (hcover : ∀ a : Fin (p-1),∀ b : Fin (q-1),
      (a.val+1)*(b.val+1) ∈ ws.map (fun ab => ab.1*ab.2)) :
    (prodSet p q).card=ws.length := by
  apply image_card_certificate _ _ ws
  · intro ab hab
    rcases hw ab hab with ⟨ha,ha',hb,hb'⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_Ioo.mpr ⟨ha,ha'⟩,Finset.mem_Ioo.mpr ⟨hb,hb'⟩⟩
  · exact hnd
  · intro ab hab
    rcases Finset.mem_product.mp hab with ⟨ha,hb⟩
    rcases Finset.mem_Ioo.mp ha with ⟨ha,ha'⟩
    rcases Finset.mem_Ioo.mp hb with ⟨hb,hb'⟩
    have h := hcover ⟨ab.1-1,by omega⟩ ⟨ab.2-1,by omega⟩
    simpa only [Nat.sub_add_cancel ha,Nat.sub_add_cancel hb] using h

def w_2_2 : List (ℕ × ℕ) := [(1,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma valid_2_2 : ∀ ab ∈ w_2_2,0 < ab.1 ∧ ab.1 < 2 ∧ 0 < ab.2 ∧ ab.2 < 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nodup_2_2 : (w_2_2.map (fun ab => ab.1*ab.2)).Nodup := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover_2_2 : ∀ x : Fin (2-1),∀ y : Fin (2-1),(x.val+1)*(y.val+1) ∈ w_2_2.map (fun ab => ab.1*ab.2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma card_2_2 : (prodSet 2 2).card=1 := by
  exact prod_card_certificate 2 2 w_2_2 valid_2_2 nodup_2_2 cover_2_2

def w_2_3 : List (ℕ × ℕ) := [(1,1),(1,2)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma valid_2_3 : ∀ ab ∈ w_2_3,0 < ab.1 ∧ ab.1 < 2 ∧ 0 < ab.2 ∧ ab.2 < 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nodup_2_3 : (w_2_3.map (fun ab => ab.1*ab.2)).Nodup := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover_2_3 : ∀ x : Fin (2-1),∀ y : Fin (3-1),(x.val+1)*(y.val+1) ∈ w_2_3.map (fun ab => ab.1*ab.2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma card_2_3 : (prodSet 2 3).card=2 := by
  exact prod_card_certificate 2 3 w_2_3 valid_2_3 nodup_2_3 cover_2_3

def w_2_5 : List (ℕ × ℕ) := [(1,1),(1,2),(1,3),(1,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma valid_2_5 : ∀ ab ∈ w_2_5,0 < ab.1 ∧ ab.1 < 2 ∧ 0 < ab.2 ∧ ab.2 < 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nodup_2_5 : (w_2_5.map (fun ab => ab.1*ab.2)).Nodup := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover_2_5 : ∀ x : Fin (2-1),∀ y : Fin (5-1),(x.val+1)*(y.val+1) ∈ w_2_5.map (fun ab => ab.1*ab.2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma card_2_5 : (prodSet 2 5).card=4 := by
  exact prod_card_certificate 2 5 w_2_5 valid_2_5 nodup_2_5 cover_2_5

def w_2_7 : List (ℕ × ℕ) := [(1,1),(1,2),(1,3),(1,4),(1,5),(1,6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma valid_2_7 : ∀ ab ∈ w_2_7,0 < ab.1 ∧ ab.1 < 2 ∧ 0 < ab.2 ∧ ab.2 < 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nodup_2_7 : (w_2_7.map (fun ab => ab.1*ab.2)).Nodup := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover_2_7 : ∀ x : Fin (2-1),∀ y : Fin (7-1),(x.val+1)*(y.val+1) ∈ w_2_7.map (fun ab => ab.1*ab.2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma card_2_7 : (prodSet 2 7).card=6 := by
  exact prod_card_certificate 2 7 w_2_7 valid_2_7 nodup_2_7 cover_2_7

def w_2_11 : List (ℕ × ℕ) := [(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma valid_2_11 : ∀ ab ∈ w_2_11,0 < ab.1 ∧ ab.1 < 2 ∧ 0 < ab.2 ∧ ab.2 < 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nodup_2_11 : (w_2_11.map (fun ab => ab.1*ab.2)).Nodup := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover_2_11 : ∀ x : Fin (2-1),∀ y : Fin (11-1),(x.val+1)*(y.val+1) ∈ w_2_11.map (fun ab => ab.1*ab.2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma card_2_11 : (prodSet 2 11).card=10 := by
  exact prod_card_certificate 2 11 w_2_11 valid_2_11 nodup_2_11 cover_2_11

def w_2_13 : List (ℕ × ℕ) := [(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma valid_2_13 : ∀ ab ∈ w_2_13,0 < ab.1 ∧ ab.1 < 2 ∧ 0 < ab.2 ∧ ab.2 < 13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nodup_2_13 : (w_2_13.map (fun ab => ab.1*ab.2)).Nodup := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover_2_13 : ∀ x : Fin (2-1),∀ y : Fin (13-1),(x.val+1)*(y.val+1) ∈ w_2_13.map (fun ab => ab.1*ab.2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma card_2_13 : (prodSet 2 13).card=12 := by
  exact prod_card_certificate 2 13 w_2_13 valid_2_13 nodup_2_13 cover_2_13

def w_2_17 : List (ℕ × ℕ) := [(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),(1,13),(1,14),(1,15),(1,16)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma valid_2_17 : ∀ ab ∈ w_2_17,0 < ab.1 ∧ ab.1 < 2 ∧ 0 < ab.2 ∧ ab.2 < 17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nodup_2_17 : (w_2_17.map (fun ab => ab.1*ab.2)).Nodup := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover_2_17 : ∀ x : Fin (2-1),∀ y : Fin (17-1),(x.val+1)*(y.val+1) ∈ w_2_17.map (fun ab => ab.1*ab.2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma card_2_17 : (prodSet 2 17).card=16 := by
  exact prod_card_certificate 2 17 w_2_17 valid_2_17 nodup_2_17 cover_2_17

def w_2_19 : List (ℕ × ℕ) := [(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),(1,13),(1,14),(1,15),(1,16),(1,17),(1,18)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma valid_2_19 : ∀ ab ∈ w_2_19,0 < ab.1 ∧ ab.1 < 2 ∧ 0 < ab.2 ∧ ab.2 < 19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nodup_2_19 : (w_2_19.map (fun ab => ab.1*ab.2)).Nodup := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover_2_19 : ∀ x : Fin (2-1),∀ y : Fin (19-1),(x.val+1)*(y.val+1) ∈ w_2_19.map (fun ab => ab.1*ab.2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma card_2_19 : (prodSet 2 19).card=18 := by
  exact prod_card_certificate 2 19 w_2_19 valid_2_19 nodup_2_19 cover_2_19

def w_3_3 : List (ℕ × ℕ) := [(1,1),(1,2),(2,2)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma valid_3_3 : ∀ ab ∈ w_3_3,0 < ab.1 ∧ ab.1 < 3 ∧ 0 < ab.2 ∧ ab.2 < 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nodup_3_3 : (w_3_3.map (fun ab => ab.1*ab.2)).Nodup := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover_3_3 : ∀ x : Fin (3-1),∀ y : Fin (3-1),(x.val+1)*(y.val+1) ∈ w_3_3.map (fun ab => ab.1*ab.2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma card_3_3 : (prodSet 3 3).card=3 := by
  exact prod_card_certificate 3 3 w_3_3 valid_3_3 nodup_3_3 cover_3_3

def w_3_5 : List (ℕ × ℕ) := [(1,1),(1,2),(1,3),(1,4),(2,3),(2,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma valid_3_5 : ∀ ab ∈ w_3_5,0 < ab.1 ∧ ab.1 < 3 ∧ 0 < ab.2 ∧ ab.2 < 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nodup_3_5 : (w_3_5.map (fun ab => ab.1*ab.2)).Nodup := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover_3_5 : ∀ x : Fin (3-1),∀ y : Fin (5-1),(x.val+1)*(y.val+1) ∈ w_3_5.map (fun ab => ab.1*ab.2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma card_3_5 : (prodSet 3 5).card=6 := by
  exact prod_card_certificate 3 5 w_3_5 valid_3_5 nodup_3_5 cover_3_5

def w_3_7 : List (ℕ × ℕ) := [(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(2,4),(2,5),(2,6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma valid_3_7 : ∀ ab ∈ w_3_7,0 < ab.1 ∧ ab.1 < 3 ∧ 0 < ab.2 ∧ ab.2 < 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nodup_3_7 : (w_3_7.map (fun ab => ab.1*ab.2)).Nodup := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover_3_7 : ∀ x : Fin (3-1),∀ y : Fin (7-1),(x.val+1)*(y.val+1) ∈ w_3_7.map (fun ab => ab.1*ab.2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma card_3_7 : (prodSet 3 7).card=9 := by
  exact prod_card_certificate 3 7 w_3_7 valid_3_7 nodup_3_7 cover_3_7

def w_3_11 : List (ℕ × ℕ) := [(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(2,6),(2,7),(2,8),(2,9),(2,10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma valid_3_11 : ∀ ab ∈ w_3_11,0 < ab.1 ∧ ab.1 < 3 ∧ 0 < ab.2 ∧ ab.2 < 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nodup_3_11 : (w_3_11.map (fun ab => ab.1*ab.2)).Nodup := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover_3_11 : ∀ x : Fin (3-1),∀ y : Fin (11-1),(x.val+1)*(y.val+1) ∈ w_3_11.map (fun ab => ab.1*ab.2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma card_3_11 : (prodSet 3 11).card=15 := by
  exact prod_card_certificate 3 11 w_3_11 valid_3_11 nodup_3_11 cover_3_11

def w_3_13 : List (ℕ × ℕ) := [(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),(2,7),(2,8),(2,9),(2,10),(2,11),(2,12)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma valid_3_13 : ∀ ab ∈ w_3_13,0 < ab.1 ∧ ab.1 < 3 ∧ 0 < ab.2 ∧ ab.2 < 13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nodup_3_13 : (w_3_13.map (fun ab => ab.1*ab.2)).Nodup := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover_3_13 : ∀ x : Fin (3-1),∀ y : Fin (13-1),(x.val+1)*(y.val+1) ∈ w_3_13.map (fun ab => ab.1*ab.2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma card_3_13 : (prodSet 3 13).card=18 := by
  exact prod_card_certificate 3 13 w_3_13 valid_3_13 nodup_3_13 cover_3_13

def w_3_17 : List (ℕ × ℕ) := [(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),(1,13),(1,14),(1,15),(1,16),(2,9),(2,10),(2,11),(2,12),(2,13),(2,14),(2,15),(2,16)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma valid_3_17 : ∀ ab ∈ w_3_17,0 < ab.1 ∧ ab.1 < 3 ∧ 0 < ab.2 ∧ ab.2 < 17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nodup_3_17 : (w_3_17.map (fun ab => ab.1*ab.2)).Nodup := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover_3_17 : ∀ x : Fin (3-1),∀ y : Fin (17-1),(x.val+1)*(y.val+1) ∈ w_3_17.map (fun ab => ab.1*ab.2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma card_3_17 : (prodSet 3 17).card=24 := by
  exact prod_card_certificate 3 17 w_3_17 valid_3_17 nodup_3_17 cover_3_17

def w_3_19 : List (ℕ × ℕ) := [(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),(1,13),(1,14),(1,15),(1,16),(1,17),(1,18),(2,10),(2,11),(2,12),(2,13),(2,14),(2,15),(2,16),(2,17),(2,18)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma valid_3_19 : ∀ ab ∈ w_3_19,0 < ab.1 ∧ ab.1 < 3 ∧ 0 < ab.2 ∧ ab.2 < 19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nodup_3_19 : (w_3_19.map (fun ab => ab.1*ab.2)).Nodup := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover_3_19 : ∀ x : Fin (3-1),∀ y : Fin (19-1),(x.val+1)*(y.val+1) ∈ w_3_19.map (fun ab => ab.1*ab.2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma card_3_19 : (prodSet 3 19).card=27 := by
  exact prod_card_certificate 3 19 w_3_19 valid_3_19 nodup_3_19 cover_3_19

def w_5_5 : List (ℕ × ℕ) := [(1,1),(1,2),(1,3),(1,4),(2,3),(2,4),(3,3),(3,4),(4,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma valid_5_5 : ∀ ab ∈ w_5_5,0 < ab.1 ∧ ab.1 < 5 ∧ 0 < ab.2 ∧ ab.2 < 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nodup_5_5 : (w_5_5.map (fun ab => ab.1*ab.2)).Nodup := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover_5_5 : ∀ x : Fin (5-1),∀ y : Fin (5-1),(x.val+1)*(y.val+1) ∈ w_5_5.map (fun ab => ab.1*ab.2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma card_5_5 : (prodSet 5 5).card=9 := by
  exact prod_card_certificate 5 5 w_5_5 valid_5_5 nodup_5_5 cover_5_5

def w_5_7 : List (ℕ × ℕ) := [(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(2,4),(3,3),(2,5),(2,6),(3,5),(4,4),(3,6),(4,5),(4,6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma valid_5_7 : ∀ ab ∈ w_5_7,0 < ab.1 ∧ ab.1 < 5 ∧ 0 < ab.2 ∧ ab.2 < 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nodup_5_7 : (w_5_7.map (fun ab => ab.1*ab.2)).Nodup := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover_5_7 : ∀ x : Fin (5-1),∀ y : Fin (7-1),(x.val+1)*(y.val+1) ∈ w_5_7.map (fun ab => ab.1*ab.2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma card_5_7 : (prodSet 5 7).card=15 := by
  exact prod_card_certificate 5 7 w_5_7 valid_5_7 nodup_5_7 cover_5_7

def w_5_11 : List (ℕ × ℕ) := [(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(2,6),(2,7),(3,5),(2,8),(2,9),(2,10),(3,7),(3,8),(3,9),(4,7),(3,10),(4,8),(4,9),(4,10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma valid_5_11 : ∀ ab ∈ w_5_11,0 < ab.1 ∧ ab.1 < 5 ∧ 0 < ab.2 ∧ ab.2 < 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nodup_5_11 : (w_5_11.map (fun ab => ab.1*ab.2)).Nodup := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover_5_11 : ∀ x : Fin (5-1),∀ y : Fin (11-1),(x.val+1)*(y.val+1) ∈ w_5_11.map (fun ab => ab.1*ab.2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma card_5_11 : (prodSet 5 11).card=24 := by
  exact prod_card_certificate 5 11 w_5_11 valid_5_11 nodup_5_11 cover_5_11

def w_5_13 : List (ℕ × ℕ) := [(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),(2,7),(3,5),(2,8),(2,9),(2,10),(3,7),(2,11),(2,12),(3,9),(4,7),(3,10),(4,8),(3,11),(3,12),(4,10),(4,11),(4,12)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma valid_5_13 : ∀ ab ∈ w_5_13,0 < ab.1 ∧ ab.1 < 5 ∧ 0 < ab.2 ∧ ab.2 < 13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nodup_5_13 : (w_5_13.map (fun ab => ab.1*ab.2)).Nodup := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover_5_13 : ∀ x : Fin (5-1),∀ y : Fin (13-1),(x.val+1)*(y.val+1) ∈ w_5_13.map (fun ab => ab.1*ab.2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma card_5_13 : (prodSet 5 13).card=29 := by
  exact prod_card_certificate 5 13 w_5_13 valid_5_13 nodup_5_13 cover_5_13

def w_5_17 : List (ℕ × ℕ) := [(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),(1,13),(1,14),(1,15),(1,16),(2,9),(2,10),(3,7),(2,11),(2,12),(2,13),(3,9),(2,14),(2,15),(2,16),(3,11),(3,12),(3,13),(4,10),(3,14),(4,11),(3,15),(3,16),(4,13),(4,14),(4,15),(4,16)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma valid_5_17 : ∀ ab ∈ w_5_17,0 < ab.1 ∧ ab.1 < 5 ∧ 0 < ab.2 ∧ ab.2 < 17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nodup_5_17 : (w_5_17.map (fun ab => ab.1*ab.2)).Nodup := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover_5_17 : ∀ x : Fin (5-1),∀ y : Fin (17-1),(x.val+1)*(y.val+1) ∈ w_5_17.map (fun ab => ab.1*ab.2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma card_5_17 : (prodSet 5 17).card=38 := by
  exact prod_card_certificate 5 17 w_5_17 valid_5_17 nodup_5_17 cover_5_17

def w_5_19 : List (ℕ × ℕ) := [(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),(1,13),(1,14),(1,15),(1,16),(1,17),(1,18),(2,10),(3,7),(2,11),(2,12),(2,13),(3,9),(2,14),(2,15),(2,16),(3,11),(2,17),(2,18),(3,13),(4,10),(3,14),(4,11),(3,15),(3,16),(3,17),(4,13),(3,18),(4,14),(4,15),(4,16),(4,17),(4,18)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma valid_5_19 : ∀ ab ∈ w_5_19,0 < ab.1 ∧ ab.1 < 5 ∧ 0 < ab.2 ∧ ab.2 < 19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nodup_5_19 : (w_5_19.map (fun ab => ab.1*ab.2)).Nodup := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover_5_19 : ∀ x : Fin (5-1),∀ y : Fin (19-1),(x.val+1)*(y.val+1) ∈ w_5_19.map (fun ab => ab.1*ab.2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma card_5_19 : (prodSet 5 19).card=44 := by
  exact prod_card_certificate 5 19 w_5_19 valid_5_19 nodup_5_19 cover_5_19

def w_7_7 : List (ℕ × ℕ) := [(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(2,4),(3,3),(2,5),(2,6),(3,5),(4,4),(3,6),(4,5),(4,6),(5,5),(5,6),(6,6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma valid_7_7 : ∀ ab ∈ w_7_7,0 < ab.1 ∧ ab.1 < 7 ∧ 0 < ab.2 ∧ ab.2 < 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nodup_7_7 : (w_7_7.map (fun ab => ab.1*ab.2)).Nodup := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover_7_7 : ∀ x : Fin (7-1),∀ y : Fin (7-1),(x.val+1)*(y.val+1) ∈ w_7_7.map (fun ab => ab.1*ab.2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma card_7_7 : (prodSet 7 7).card=18 := by
  exact prod_card_certificate 7 7 w_7_7 valid_7_7 nodup_7_7 cover_7_7

def w_7_11 : List (ℕ × ℕ) := [(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(2,6),(2,7),(3,5),(2,8),(2,9),(2,10),(3,7),(3,8),(5,5),(3,9),(4,7),(3,10),(4,8),(5,7),(4,9),(4,10),(6,7),(5,9),(6,8),(5,10),(6,9),(6,10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma valid_7_11 : ∀ ab ∈ w_7_11,0 < ab.1 ∧ ab.1 < 7 ∧ 0 < ab.2 ∧ ab.2 < 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nodup_7_11 : (w_7_11.map (fun ab => ab.1*ab.2)).Nodup := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover_7_11 : ∀ x : Fin (7-1),∀ y : Fin (11-1),(x.val+1)*(y.val+1) ∈ w_7_11.map (fun ab => ab.1*ab.2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma card_7_11 : (prodSet 7 11).card=32 := by
  exact prod_card_certificate 7 11 w_7_11 valid_7_11 nodup_7_11 cover_7_11

def w_7_13 : List (ℕ × ℕ) := [(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),(2,7),(3,5),(2,8),(2,9),(2,10),(3,7),(2,11),(2,12),(5,5),(3,9),(4,7),(3,10),(4,8),(3,11),(5,7),(3,12),(4,10),(6,7),(4,11),(5,9),(4,12),(5,10),(6,9),(5,11),(5,12),(6,11),(6,12)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma valid_7_13 : ∀ ab ∈ w_7_13,0 < ab.1 ∧ ab.1 < 7 ∧ 0 < ab.2 ∧ ab.2 < 13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nodup_7_13 : (w_7_13.map (fun ab => ab.1*ab.2)).Nodup := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover_7_13 : ∀ x : Fin (7-1),∀ y : Fin (13-1),(x.val+1)*(y.val+1) ∈ w_7_13.map (fun ab => ab.1*ab.2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma card_7_13 : (prodSet 7 13).card=39 := by
  exact prod_card_certificate 7 13 w_7_13 valid_7_13 nodup_7_13 cover_7_13

def w_7_17 : List (ℕ × ℕ) := [(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),(1,13),(1,14),(1,15),(1,16),(2,9),(2,10),(3,7),(2,11),(2,12),(5,5),(2,13),(3,9),(2,14),(2,15),(2,16),(3,11),(5,7),(3,12),(3,13),(4,10),(3,14),(4,11),(3,15),(3,16),(5,10),(4,13),(6,9),(5,11),(4,14),(4,15),(4,16),(5,13),(6,11),(5,14),(6,12),(5,15),(6,13),(5,16),(6,14),(6,15),(6,16)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma valid_7_17 : ∀ ab ∈ w_7_17,0 < ab.1 ∧ ab.1 < 7 ∧ 0 < ab.2 ∧ ab.2 < 17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nodup_7_17 : (w_7_17.map (fun ab => ab.1*ab.2)).Nodup := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover_7_17 : ∀ x : Fin (7-1),∀ y : Fin (17-1),(x.val+1)*(y.val+1) ∈ w_7_17.map (fun ab => ab.1*ab.2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma card_7_17 : (prodSet 7 17).card=53 := by
  exact prod_card_certificate 7 17 w_7_17 valid_7_17 nodup_7_17 cover_7_17

def w_7_19 : List (ℕ × ℕ) := [(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),(1,13),(1,14),(1,15),(1,16),(1,17),(1,18),(2,10),(3,7),(2,11),(2,12),(5,5),(2,13),(3,9),(2,14),(2,15),(2,16),(3,11),(2,17),(5,7),(2,18),(3,13),(4,10),(3,14),(4,11),(3,15),(3,16),(5,10),(3,17),(4,13),(3,18),(5,11),(4,14),(4,15),(4,16),(5,13),(6,11),(4,17),(5,14),(4,18),(5,15),(6,13),(5,16),(6,14),(5,17),(5,18),(6,16),(6,17),(6,18)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma valid_7_19 : ∀ ab ∈ w_7_19,0 < ab.1 ∧ ab.1 < 7 ∧ 0 < ab.2 ∧ ab.2 < 19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nodup_7_19 : (w_7_19.map (fun ab => ab.1*ab.2)).Nodup := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover_7_19 : ∀ x : Fin (7-1),∀ y : Fin (19-1),(x.val+1)*(y.val+1) ∈ w_7_19.map (fun ab => ab.1*ab.2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma card_7_19 : (prodSet 7 19).card=60 := by
  exact prod_card_certificate 7 19 w_7_19 valid_7_19 nodup_7_19 cover_7_19

def w_11_11 : List (ℕ × ℕ) := [(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(2,6),(2,7),(3,5),(2,8),(2,9),(2,10),(3,7),(3,8),(5,5),(3,9),(4,7),(3,10),(4,8),(5,7),(4,9),(4,10),(6,7),(5,9),(6,8),(7,7),(5,10),(6,9),(7,8),(6,10),(7,9),(8,8),(7,10),(8,9),(8,10),(9,9),(9,10),(10,10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma valid_11_11 : ∀ ab ∈ w_11_11,0 < ab.1 ∧ ab.1 < 11 ∧ 0 < ab.2 ∧ ab.2 < 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nodup_11_11 : (w_11_11.map (fun ab => ab.1*ab.2)).Nodup := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover_11_11 : ∀ x : Fin (11-1),∀ y : Fin (11-1),(x.val+1)*(y.val+1) ∈ w_11_11.map (fun ab => ab.1*ab.2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma card_11_11 : (prodSet 11 11).card=42 := by
  exact prod_card_certificate 11 11 w_11_11 valid_11_11 nodup_11_11 cover_11_11

def w_11_13 : List (ℕ × ℕ) := [(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),(2,7),(3,5),(2,8),(2,9),(2,10),(3,7),(2,11),(2,12),(5,5),(3,9),(4,7),(3,10),(4,8),(3,11),(5,7),(3,12),(4,10),(6,7),(4,11),(5,9),(4,12),(7,7),(5,10),(6,9),(5,11),(7,8),(5,12),(7,9),(8,8),(6,11),(7,10),(6,12),(7,11),(8,10),(9,9),(7,12),(8,11),(9,10),(8,12),(9,11),(10,10),(9,12),(10,11),(10,12)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma valid_11_13 : ∀ ab ∈ w_11_13,0 < ab.1 ∧ ab.1 < 11 ∧ 0 < ab.2 ∧ ab.2 < 13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nodup_11_13 : (w_11_13.map (fun ab => ab.1*ab.2)).Nodup := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover_11_13 : ∀ x : Fin (11-1),∀ y : Fin (13-1),(x.val+1)*(y.val+1) ∈ w_11_13.map (fun ab => ab.1*ab.2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma card_11_13 : (prodSet 11 13).card=56 := by
  exact prod_card_certificate 11 13 w_11_13 valid_11_13 nodup_11_13 cover_11_13

def w_11_17 : List (ℕ × ℕ) := [(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),(1,13),(1,14),(1,15),(1,16),(2,9),(2,10),(3,7),(2,11),(2,12),(5,5),(2,13),(3,9),(2,14),(2,15),(2,16),(3,11),(5,7),(3,12),(3,13),(4,10),(3,14),(4,11),(3,15),(3,16),(7,7),(5,10),(4,13),(6,9),(5,11),(4,14),(4,15),(7,9),(4,16),(5,13),(6,11),(5,14),(6,12),(5,15),(7,11),(6,13),(5,16),(9,9),(6,14),(8,11),(6,15),(7,13),(6,16),(7,14),(9,11),(10,10),(8,13),(7,15),(9,12),(10,11),(7,16),(9,13),(8,15),(9,14),(8,16),(10,13),(9,15),(10,14),(9,16),(10,15),(10,16)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma valid_11_17 : ∀ ab ∈ w_11_17,0 < ab.1 ∧ ab.1 < 11 ∧ 0 < ab.2 ∧ ab.2 < 17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nodup_11_17 : (w_11_17.map (fun ab => ab.1*ab.2)).Nodup := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover_11_17 : ∀ x : Fin (11-1),∀ y : Fin (17-1),(x.val+1)*(y.val+1) ∈ w_11_17.map (fun ab => ab.1*ab.2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma card_11_17 : (prodSet 11 17).card=77 := by
  exact prod_card_certificate 11 17 w_11_17 valid_11_17 nodup_11_17 cover_11_17

def w_11_19 : List (ℕ × ℕ) := [(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),(1,13),(1,14),(1,15),(1,16),(1,17),(1,18),(2,10),(3,7),(2,11),(2,12),(5,5),(2,13),(3,9),(2,14),(2,15),(2,16),(3,11),(2,17),(5,7),(2,18),(3,13),(4,10),(3,14),(4,11),(3,15),(3,16),(7,7),(5,10),(3,17),(4,13),(3,18),(5,11),(4,14),(4,15),(7,9),(4,16),(5,13),(6,11),(4,17),(5,14),(4,18),(5,15),(7,11),(6,13),(5,16),(9,9),(6,14),(5,17),(8,11),(5,18),(7,13),(6,16),(7,14),(9,11),(10,10),(6,17),(8,13),(7,15),(6,18),(10,11),(7,16),(9,13),(7,17),(8,15),(7,18),(8,16),(10,13),(9,15),(8,17),(10,14),(8,18),(10,15),(9,17),(10,16),(9,18),(10,17),(10,18)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma valid_11_19 : ∀ ab ∈ w_11_19,0 < ab.1 ∧ ab.1 < 11 ∧ 0 < ab.2 ∧ ab.2 < 19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nodup_11_19 : (w_11_19.map (fun ab => ab.1*ab.2)).Nodup := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover_11_19 : ∀ x : Fin (11-1),∀ y : Fin (19-1),(x.val+1)*(y.val+1) ∈ w_11_19.map (fun ab => ab.1*ab.2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma card_11_19 : (prodSet 11 19).card=89 := by
  exact prod_card_certificate 11 19 w_11_19 valid_11_19 nodup_11_19 cover_11_19

def w_13_13 : List (ℕ × ℕ) := [(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),(2,7),(3,5),(2,8),(2,9),(2,10),(3,7),(2,11),(2,12),(5,5),(3,9),(4,7),(3,10),(4,8),(3,11),(5,7),(3,12),(4,10),(6,7),(4,11),(5,9),(4,12),(7,7),(5,10),(6,9),(5,11),(7,8),(5,12),(7,9),(8,8),(6,11),(7,10),(6,12),(7,11),(8,10),(9,9),(7,12),(8,11),(9,10),(8,12),(9,11),(10,10),(9,12),(10,11),(10,12),(11,11),(11,12),(12,12)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma valid_13_13 : ∀ ab ∈ w_13_13,0 < ab.1 ∧ ab.1 < 13 ∧ 0 < ab.2 ∧ ab.2 < 13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nodup_13_13 : (w_13_13.map (fun ab => ab.1*ab.2)).Nodup := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover_13_13 : ∀ x : Fin (13-1),∀ y : Fin (13-1),(x.val+1)*(y.val+1) ∈ w_13_13.map (fun ab => ab.1*ab.2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma card_13_13 : (prodSet 13 13).card=59 := by
  exact prod_card_certificate 13 13 w_13_13 valid_13_13 nodup_13_13 cover_13_13

def w_13_17 : List (ℕ × ℕ) := [(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),(1,13),(1,14),(1,15),(1,16),(2,9),(2,10),(3,7),(2,11),(2,12),(5,5),(2,13),(3,9),(2,14),(2,15),(2,16),(3,11),(5,7),(3,12),(3,13),(4,10),(3,14),(4,11),(3,15),(3,16),(7,7),(5,10),(4,13),(6,9),(5,11),(4,14),(4,15),(7,9),(4,16),(5,13),(6,11),(5,14),(6,12),(5,15),(7,11),(6,13),(5,16),(9,9),(6,14),(8,11),(6,15),(7,13),(6,16),(7,14),(9,11),(10,10),(8,13),(7,15),(9,12),(10,11),(7,16),(9,13),(8,15),(11,11),(9,14),(8,16),(10,13),(11,12),(9,15),(10,14),(11,13),(9,16),(10,15),(11,14),(12,13),(10,16),(11,15),(12,14),(11,16),(12,15),(12,16)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma valid_13_17 : ∀ ab ∈ w_13_17,0 < ab.1 ∧ ab.1 < 13 ∧ 0 < ab.2 ∧ ab.2 < 17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nodup_13_17 : (w_13_17.map (fun ab => ab.1*ab.2)).Nodup := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover_13_17 : ∀ x : Fin (13-1),∀ y : Fin (17-1),(x.val+1)*(y.val+1) ∈ w_13_17.map (fun ab => ab.1*ab.2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma card_13_17 : (prodSet 13 17).card=87 := by
  exact prod_card_certificate 13 17 w_13_17 valid_13_17 nodup_13_17 cover_13_17

def w_13_19 : List (ℕ × ℕ) := [(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),(1,13),(1,14),(1,15),(1,16),(1,17),(1,18),(2,10),(3,7),(2,11),(2,12),(5,5),(2,13),(3,9),(2,14),(2,15),(2,16),(3,11),(2,17),(5,7),(2,18),(3,13),(4,10),(3,14),(4,11),(3,15),(3,16),(7,7),(5,10),(3,17),(4,13),(3,18),(5,11),(4,14),(4,15),(7,9),(4,16),(5,13),(6,11),(4,17),(5,14),(4,18),(5,15),(7,11),(6,13),(5,16),(9,9),(6,14),(5,17),(8,11),(5,18),(7,13),(6,16),(7,14),(9,11),(10,10),(6,17),(8,13),(7,15),(6,18),(10,11),(7,16),(9,13),(7,17),(8,15),(11,11),(7,18),(8,16),(10,13),(11,12),(9,15),(8,17),(10,14),(11,13),(8,18),(10,15),(9,17),(11,14),(12,13),(10,16),(9,18),(11,15),(12,14),(10,17),(11,16),(10,18),(11,17),(12,16),(11,18),(12,17),(12,18)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma valid_13_19 : ∀ ab ∈ w_13_19,0 < ab.1 ∧ ab.1 < 13 ∧ 0 < ab.2 ∧ ab.2 < 19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nodup_13_19 : (w_13_19.map (fun ab => ab.1*ab.2)).Nodup := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover_13_19 : ∀ x : Fin (13-1),∀ y : Fin (19-1),(x.val+1)*(y.val+1) ∈ w_13_19.map (fun ab => ab.1*ab.2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma card_13_19 : (prodSet 13 19).card=102 := by
  exact prod_card_certificate 13 19 w_13_19 valid_13_19 nodup_13_19 cover_13_19

def w_17_17 : List (ℕ × ℕ) := [(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),(1,13),(1,14),(1,15),(1,16),(2,9),(2,10),(3,7),(2,11),(2,12),(5,5),(2,13),(3,9),(2,14),(2,15),(2,16),(3,11),(5,7),(3,12),(3,13),(4,10),(3,14),(4,11),(3,15),(3,16),(7,7),(5,10),(4,13),(6,9),(5,11),(4,14),(4,15),(7,9),(4,16),(5,13),(6,11),(5,14),(6,12),(5,15),(7,11),(6,13),(5,16),(9,9),(6,14),(8,11),(6,15),(7,13),(6,16),(7,14),(9,11),(10,10),(8,13),(7,15),(9,12),(10,11),(7,16),(9,13),(8,15),(11,11),(9,14),(8,16),(10,13),(11,12),(9,15),(10,14),(11,13),(9,16),(10,15),(11,14),(12,13),(10,16),(11,15),(12,14),(13,13),(11,16),(12,15),(13,14),(12,16),(13,15),(14,14),(13,16),(14,15),(14,16),(15,15),(15,16),(16,16)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma valid_17_17 : ∀ ab ∈ w_17_17,0 < ab.1 ∧ ab.1 < 17 ∧ 0 < ab.2 ∧ ab.2 < 17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nodup_17_17 : (w_17_17.map (fun ab => ab.1*ab.2)).Nodup := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover_17_17 : ∀ x : Fin (17-1),∀ y : Fin (17-1),(x.val+1)*(y.val+1) ∈ w_17_17.map (fun ab => ab.1*ab.2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma card_17_17 : (prodSet 17 17).card=97 := by
  exact prod_card_certificate 17 17 w_17_17 valid_17_17 nodup_17_17 cover_17_17

def w_17_19 : List (ℕ × ℕ) := [(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),(1,13),(1,14),(1,15),(1,16),(1,17),(1,18),(2,10),(3,7),(2,11),(2,12),(5,5),(2,13),(3,9),(2,14),(2,15),(2,16),(3,11),(2,17),(5,7),(2,18),(3,13),(4,10),(3,14),(4,11),(3,15),(3,16),(7,7),(5,10),(3,17),(4,13),(3,18),(5,11),(4,14),(4,15),(7,9),(4,16),(5,13),(6,11),(4,17),(5,14),(4,18),(5,15),(7,11),(6,13),(5,16),(9,9),(6,14),(5,17),(8,11),(5,18),(7,13),(6,16),(7,14),(9,11),(10,10),(6,17),(8,13),(7,15),(6,18),(10,11),(7,16),(9,13),(7,17),(8,15),(11,11),(7,18),(8,16),(10,13),(11,12),(9,15),(8,17),(10,14),(11,13),(8,18),(10,15),(9,17),(11,14),(12,13),(10,16),(9,18),(11,15),(12,14),(13,13),(10,17),(11,16),(10,18),(13,14),(11,17),(12,16),(13,15),(14,14),(11,18),(12,17),(13,16),(14,15),(12,18),(13,17),(14,16),(15,15),(13,18),(14,17),(15,16),(14,18),(15,17),(16,16),(15,18),(16,17),(16,18)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma valid_17_19 : ∀ ab ∈ w_17_19,0 < ab.1 ∧ ab.1 < 17 ∧ 0 < ab.2 ∧ ab.2 < 19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nodup_17_19 : (w_17_19.map (fun ab => ab.1*ab.2)).Nodup := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover_17_19 : ∀ x : Fin (17-1),∀ y : Fin (19-1),(x.val+1)*(y.val+1) ∈ w_17_19.map (fun ab => ab.1*ab.2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma card_17_19 : (prodSet 17 19).card=120 := by
  exact prod_card_certificate 17 19 w_17_19 valid_17_19 nodup_17_19 cover_17_19

def w_19_19 : List (ℕ × ℕ) := [(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),(1,13),(1,14),(1,15),(1,16),(1,17),(1,18),(2,10),(3,7),(2,11),(2,12),(5,5),(2,13),(3,9),(2,14),(2,15),(2,16),(3,11),(2,17),(5,7),(2,18),(3,13),(4,10),(3,14),(4,11),(3,15),(3,16),(7,7),(5,10),(3,17),(4,13),(3,18),(5,11),(4,14),(4,15),(7,9),(4,16),(5,13),(6,11),(4,17),(5,14),(4,18),(5,15),(7,11),(6,13),(5,16),(9,9),(6,14),(5,17),(8,11),(5,18),(7,13),(6,16),(7,14),(9,11),(10,10),(6,17),(8,13),(7,15),(6,18),(10,11),(7,16),(9,13),(7,17),(8,15),(11,11),(7,18),(8,16),(10,13),(11,12),(9,15),(8,17),(10,14),(11,13),(8,18),(10,15),(9,17),(11,14),(12,13),(10,16),(9,18),(11,15),(12,14),(13,13),(10,17),(11,16),(10,18),(13,14),(11,17),(12,16),(13,15),(14,14),(11,18),(12,17),(13,16),(14,15),(12,18),(13,17),(14,16),(15,15),(13,18),(14,17),(15,16),(14,18),(15,17),(16,16),(15,18),(16,17),(16,18),(17,17),(17,18),(18,18)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma valid_19_19 : ∀ ab ∈ w_19_19,0 < ab.1 ∧ ab.1 < 19 ∧ 0 < ab.2 ∧ ab.2 < 19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nodup_19_19 : (w_19_19.map (fun ab => ab.1*ab.2)).Nodup := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover_19_19 : ∀ x : Fin (19-1),∀ y : Fin (19-1),(x.val+1)*(y.val+1) ∈ w_19_19.map (fun ab => ab.1*ab.2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma card_19_19 : (prodSet 19 19).card=123 := by
  exact prod_card_certificate 19 19 w_19_19 valid_19_19 nodup_19_19 cover_19_19

end Product219947
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Product219947.root : [(OMA.S_mo_219947.prodSet 2 2).card,(OMA.S_mo_219947.prodSet 2 3).card,(OMA.S_mo_219947.prodSet 2 5).card,(OMA.S_mo_219947.prodSet 2 7).card,(OMA.S_mo_219947.prodSet 2 11).card,(OMA.S_mo_219947.prodSet 2 13).card,(OMA.S_mo_219947.prodSet 2 17).card,(OMA.S_mo_219947.prodSet 2 19).card,(OMA.S_mo_219947.prodSet 3 3).card,(OMA.S_mo_219947.prodSet 3 5).card,(OMA.S_mo_219947.prodSet 3 7).card,(OMA.S_mo_219947.prodSet 3 11).card,(OMA.S_mo_219947.prodSet 3 13).card,(OMA.S_mo_219947.prodSet 3 17).card,(OMA.S_mo_219947.prodSet 3 19).card,(OMA.S_mo_219947.prodSet 5 5).card,(OMA.S_mo_219947.prodSet 5 7).card,(OMA.S_mo_219947.prodSet 5 11).card,(OMA.S_mo_219947.prodSet 5 13).card,(OMA.S_mo_219947.prodSet 5 17).card,(OMA.S_mo_219947.prodSet 5 19).card,(OMA.S_mo_219947.prodSet 7 7).card,(OMA.S_mo_219947.prodSet 7 11).card,(OMA.S_mo_219947.prodSet 7 13).card,(OMA.S_mo_219947.prodSet 7 17).card,(OMA.S_mo_219947.prodSet 7 19).card,(OMA.S_mo_219947.prodSet 11 11).card,(OMA.S_mo_219947.prodSet 11 13).card,(OMA.S_mo_219947.prodSet 11 17).card,(OMA.S_mo_219947.prodSet 11 19).card,(OMA.S_mo_219947.prodSet 13 13).card,(OMA.S_mo_219947.prodSet 13 17).card,(OMA.S_mo_219947.prodSet 13 19).card,(OMA.S_mo_219947.prodSet 17 17).card,(OMA.S_mo_219947.prodSet 17 19).card,(OMA.S_mo_219947.prodSet 19 19).card] = [1,2,4,6,10,12,16,18,3,6,9,15,18,24,27,9,15,24,29,38,44,18,32,39,53,60,42,56,77,89,59,87,102,97,120,123] := by
  rw [Product219947.card_2_2,Product219947.card_2_3,Product219947.card_2_5,Product219947.card_2_7,Product219947.card_2_11,Product219947.card_2_13,Product219947.card_2_17,Product219947.card_2_19,Product219947.card_3_3,Product219947.card_3_5,Product219947.card_3_7,Product219947.card_3_11,Product219947.card_3_13,Product219947.card_3_17,Product219947.card_3_19,Product219947.card_5_5,Product219947.card_5_7,Product219947.card_5_11,Product219947.card_5_13,Product219947.card_5_17,Product219947.card_5_19,Product219947.card_7_7,Product219947.card_7_11,Product219947.card_7_13,Product219947.card_7_17,Product219947.card_7_19,Product219947.card_11_11,Product219947.card_11_13,Product219947.card_11_17,Product219947.card_11_19,Product219947.card_13_13,Product219947.card_13_17,Product219947.card_13_19,Product219947.card_17_17,Product219947.card_17_19,Product219947.card_19_19]

theorem OMA.solution : type_of% @OMA.S_mo_219947.main := by
  change [(OMA.S_mo_219947.prodSet 2 2).card, (OMA.S_mo_219947.prodSet 2 3).card, (OMA.S_mo_219947.prodSet 2 5).card, (OMA.S_mo_219947.prodSet 2 7).card, (OMA.S_mo_219947.prodSet 2 11).card, (OMA.S_mo_219947.prodSet 2 13).card, (OMA.S_mo_219947.prodSet 2 17).card, (OMA.S_mo_219947.prodSet 2 19).card, (OMA.S_mo_219947.prodSet 3 3).card, (OMA.S_mo_219947.prodSet 3 5).card, (OMA.S_mo_219947.prodSet 3 7).card, (OMA.S_mo_219947.prodSet 3 11).card, (OMA.S_mo_219947.prodSet 3 13).card, (OMA.S_mo_219947.prodSet 3 17).card, (OMA.S_mo_219947.prodSet 3 19).card, (OMA.S_mo_219947.prodSet 5 5).card, (OMA.S_mo_219947.prodSet 5 7).card, (OMA.S_mo_219947.prodSet 5 11).card, (OMA.S_mo_219947.prodSet 5 13).card, (OMA.S_mo_219947.prodSet 5 17).card, (OMA.S_mo_219947.prodSet 5 19).card, (OMA.S_mo_219947.prodSet 7 7).card, (OMA.S_mo_219947.prodSet 7 11).card, (OMA.S_mo_219947.prodSet 7 13).card, (OMA.S_mo_219947.prodSet 7 17).card, (OMA.S_mo_219947.prodSet 7 19).card, (OMA.S_mo_219947.prodSet 11 11).card, (OMA.S_mo_219947.prodSet 11 13).card, (OMA.S_mo_219947.prodSet 11 17).card, (OMA.S_mo_219947.prodSet 11 19).card, (OMA.S_mo_219947.prodSet 13 13).card, (OMA.S_mo_219947.prodSet 13 17).card, (OMA.S_mo_219947.prodSet 13 19).card, (OMA.S_mo_219947.prodSet 17 17).card, (OMA.S_mo_219947.prodSet 17 19).card, (OMA.S_mo_219947.prodSet 19 19).card] = _
  exact Product219947.root
