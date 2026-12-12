import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R3

/-!
## Counting shared-vertex cases for any number of points

The geometry below retains the two lemmas from the original solution.
The new double count uses only the no-four condition. For 37 points there
are 3 * 34 possible marked pairs per triangle. Hence 7770 * 102 / 2 = 396270
bounds the five-sets, strengthening the requested bound of 407925.
-/

open Erdos827 EuclideanGeometry Finset
open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d19c829ff3823c11f91450d5bb0a60d25235a7/proofs/Erdos827.erdos_827.variants.n_five_le.R3.H1.lean#L8-L50 (original geometric lemmas)
private lemma rad_eq {T : Finset ℝ²} (hT : T.card = 3) {r s : ℝ}
    (hr : OnCircleOfRadius T r) (hs : OnCircleOfRadius T s) : r = s := by
  obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < T.card)
  obtain ⟨a, b, hab, hE⟩ := card_eq_two.mp (show (T.erase x).card = 2 by
    have := card_erase_add_one hx; omega)
  have hT' : insert x {a, b} = T := by rw [← hE, insert_erase hx]
  obtain ⟨c, hc⟩ := hT' ▸ hr
  obtain ⟨d, hd⟩ := hT' ▸ hs
  by_cases hcd : c = d
  · exact (hc x (by simp)).symm.trans (hcd ▸ hd x (by simp))
  · have := eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hcd hab
      (hc a (by simp)) (hc b (by simp)) (hc x (by simp))
      (hd a (by simp)) (hd b (by simp)) (hd x (by simp))
    exact False.elim ((notMem_erase x T) (by rw [hE]; rcases this with h | h <;> simp [h]))

private lemma no_three {X E : Finset ℝ²} (hX : NoFourConcyclic (X : Set ℝ²))
    (hEX : E ⊆ X) (hE : E.card = 2) {x y z : ℝ²}
    (hxX : x ∈ X) (hyX : y ∈ X) (hzX : z ∈ X)
    (hx : x ∉ E) (hy : y ∉ E) (hz : z ∉ E)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {r : ℝ}
    (h₁ : OnCircleOfRadius (insert x E) r) (h₂ : OnCircleOfRadius (insert y E) r)
    (h₃ : OnCircleOfRadius (insert z E) r) : False := by
  have ne_c {u v c : ℝ²} (huX : u ∈ X) (hvX : v ∈ X) (hu : u ∉ E) (hv : v ∉ E) (huv : u ≠ v)
      (huc : ∀ w ∈ insert u E, dist w c = r) (hvc : ∀ w ∈ insert v E, dist w c = r) : False := by
    apply hX (↑(insert u (insert v E)) : Set ℝ²)
    · intro w hw; simp only [mem_coe, mem_insert] at hw
      rcases hw with rfl | rfl | hw; exacts [huX, hvX, hEX hw]
    · rw [Set.ncard_coe_finset, card_insert_of_notMem (by simp [huv, hu]),
        card_insert_of_notMem hv, hE]
    · exact ⟨c, r, fun w hw => by
        simp only [mem_coe, mem_insert] at hw
        rcases hw with rfl | hw
        · exact huc _ (mem_insert_self ..)
        · exact hvc w (mem_insert.mpr hw)⟩
  obtain ⟨c, hc⟩ := h₁; obtain ⟨d, hd⟩ := h₂; obtain ⟨e, he⟩ := h₃
  have hcd : c ≠ d := fun h => ne_c hxX hyX hx hy hxy hc (h ▸ hd)
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hE
  obtain h | h := eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hab hcd
    ((dist_comm _ _).trans (hc a (by simp))) ((dist_comm _ _).trans (hd a (by simp)))
    ((dist_comm _ _).trans (he a (by simp))) ((dist_comm _ _).trans (hc b (by simp)))
    ((dist_comm _ _).trans (hd b (by simp))) ((dist_comm _ _).trans (he b (by simp)))
  · exact ne_c hxX hzX hx hz hxz hc (h ▸ he)
  · exact ne_c hyX hzX hy hz hyz hd (h ▸ he)

/-- At most two triangles in the family pass through any prescribed chord. -/
private lemma chord {X P E : Finset ℝ²} (gp : NoFourConcyclic (X : Set ℝ²))
    (hp : P.card = 3) (he : E.card = 2)
    (S : Finset (Finset ℝ²)) (ok : ∀ Q ∈ S, Q ∈ X.powersetCard 3 ∧ E ⊆ Q ∧
      ∃ r, OnCircleOfRadius P r ∧ OnCircleOfRadius Q r) : S.card ≤ 2 := by
  by_contra! h
  obtain ⟨U, u, V, v, W, w, uv, uw, vw⟩ := two_lt_card.mp h
  have ext (Q) (hq : Q ∈ S) :
      ∃ x ∈ X, x ∉ E ∧ Q = insert x E ∧ ∃ r, OnCircleOfRadius P r ∧ OnCircleOfRadius Q r := by
    obtain ⟨a,b,c⟩ := ok Q hq
    obtain ⟨sub,n⟩ := mem_powersetCard.mp a
    obtain ⟨x,xq,xe⟩ := exists_mem_notMem_of_card_lt_card (show E.card < Q.card by omega)
    exact ⟨x, sub xq, xe, (eq_of_subset_of_card_le (insert_subset xq b)
      (by rw [card_insert_of_notMem xe]; omega)).symm, c⟩
  obtain ⟨x,hx,xE,rfl,r,rp,rx⟩ := ext U u
  obtain ⟨y,hy,yE,rfl,s,sp,sy⟩ := ext V v
  obtain ⟨z,hz,zE,rfl,t,tp,tz⟩ := ext W w
  have ex := ((ok _ u).2.1).trans (mem_powersetCard.mp (ok _ u).1).1
  exact no_three gp ex he hx hy hz xE yE zE (by rintro rfl; contradiction)
    (by rintro rfl; contradiction) (by rintro rfl; contradiction) rx
    ((rad_eq hp sp rp) ▸ sy) ((rad_eq hp tp rp) ▸ tz)

private def tie (P Q : Finset ℝ²) : Prop :=
  (P ∩ Q).card = 1 ∧ ∃ r, OnCircleOfRadius P r ∧ OnCircleOfRadius Q r

/-- Mark an ordered pair in Q with first entry in P and second entry outside P.
There are two marks per Q, and at most two Q per mark. -/
private lemma partners (X : Finset ℝ²) (gp : NoFourConcyclic (X : Set ℝ²))
    (P : Finset ℝ²) (hp : P ∈ X.powersetCard 3) :
    ((X.powersetCard 3).filter (tie P)).card ≤ 3 * (X.card - 3) := by
  obtain ⟨sub,p⟩ := mem_powersetCard.mp hp
  let S := (X.powersetCard 3).filter (tie P)
  let T := P ×ˢ (X \ P)
  let R := fun (Q : Finset ℝ²) (e : ℝ² × ℝ²) => e.1 ∈ Q ∧ e.2 ∈ Q
  have lo (Q) (h : Q ∈ S) : 2 ≤ (T.bipartiteAbove R Q).card := by
    obtain ⟨q,i,_⟩ := mem_filter.mp h
    obtain ⟨qx,qq⟩ := mem_powersetCard.mp q
    have small : (P ∩ Q) ×ˢ (Q \ P) ⊆ T.bipartiteAbove R Q := by
      rintro ⟨a,b⟩ h
      obtain ⟨ha,hb⟩ := mem_product.mp h
      obtain ⟨ap,aq⟩ := mem_inter.mp ha
      obtain ⟨bq,bp⟩ := mem_sdiff.mp hb
      exact mem_filter.mpr ⟨mem_product.mpr ⟨ap,mem_sdiff.mpr ⟨qx bq,bp⟩⟩,aq,bq⟩
    refine le_trans ?_ (card_le_card small)
    have c := card_sdiff_add_card_inter Q P
    rw [inter_comm Q] at c
    rw [card_product,i,one_mul]
    omega
  have hi (e) (h : e ∈ T) : (S.bipartiteBelow R e).card ≤ 2 := by
    obtain ⟨a,b⟩ := mem_product.mp h
    have ne : e.1 ≠ e.2 := fun he => (mem_sdiff.mp b).2 (he ▸ a)
    apply chord (P := P) (E := {e.1,e.2}) gp p (by simp [ne])
    intro Q hq
    obtain ⟨m,x,y⟩ := mem_filter.mp hq
    exact ⟨(mem_filter.mp m).1, insert_subset x (singleton_subset_iff.mpr y),
      (mem_filter.mp m).2.2⟩
  have count := card_mul_le_card_mul R lo hi
  unfold T at count
  rw [card_product,card_sdiff_of_subset sub,p] at count
  change S.card ≤ 3 * (X.card - 3)
  omega

/-- Each affected five-set can be charged to either witness triangle. -/
theorem shared_vertex_count (X : Finset ℝ²) (gp : NoFourConcyclic (X : Set ℝ²)) :
    ((X.powersetCard 5).filter (fun Y =>
      ∃ P ∈ Y.powersetCard 3, ∃ Q ∈ Y.powersetCard 3, P ≠ Q ∧ (P ∩ Q).card = 1 ∧
        ∃ r, OnCircleOfRadius P r ∧ OnCircleOfRadius Q r)).card * 2 ≤
      X.card.choose 3 * (3 * (X.card - 3)) := by
  let C := X.powersetCard 3
  let F := (X.powersetCard 5).filter (fun Y =>
    ∃ P ∈ Y.powersetCard 3, ∃ Q ∈ Y.powersetCard 3, P ≠ Q ∧ tie P Q)
  let R := fun Y P => ∃ Q ∈ C, tie P Q ∧ P ∪ Q = Y
  have lo (Y) (h : Y ∈ F) : 2 ≤ (C.bipartiteAbove R Y).card := by
    obtain ⟨m,P,u,Q,v,pq,t⟩ := mem_filter.mp h
    obtain ⟨yx,y5⟩ := mem_powersetCard.mp m
    obtain ⟨py,p⟩ := mem_powersetCard.mp u
    obtain ⟨qy,q⟩ := mem_powersetCard.mp v
    have pc : P ∈ C := mem_powersetCard.mpr ⟨py.trans yx,p⟩
    have qc : Q ∈ C := mem_powersetCard.mpr ⟨qy.trans yx,q⟩
    have e : P ∪ Q = Y := eq_of_subset_of_card_le (union_subset py qy) (by
      have := card_union_add_card_inter P Q
      rw [t.1] at this
      omega)
    obtain ⟨i,r,a,b⟩ := t
    change 1 < (C.bipartiteAbove R Y).card
    apply one_lt_card.mpr
    exact ⟨P, mem_filter.mpr ⟨pc,Q,qc,⟨i,r,a,b⟩,e⟩,
      Q, mem_filter.mpr ⟨qc,P,pc,⟨by rwa [inter_comm],r,b,a⟩,by rwa [union_comm]⟩, pq⟩
  have hi (P) (hp : P ∈ C) : (F.bipartiteBelow R P).card ≤ 3 * (X.card - 3) := by
    have sub : F.bipartiteBelow R P ⊆ (C.filter (tie P)).image (P ∪ ·) := by
      intro Y hy
      obtain ⟨_,Q,q,t,e⟩ := mem_filter.mp hy
      exact mem_image.mpr ⟨Q,mem_filter.mpr ⟨q,t⟩,e⟩
    exact (card_le_card sub).trans (card_image_le.trans (partners X gp P hp))
  have count := card_mul_le_card_mul R lo hi
  unfold C at count
  rw [card_powersetCard] at count
  refine le_trans (Nat.mul_le_mul_right _ ?_) count
  apply card_le_card
  exact fun Y h => mem_filter.mpr (mem_filter.mp h)

theorem OMA.solution : OMA.R_Erdos827_erdos_827_variants_n_five_le_R3.H1 := by
  intro X n gp
  have h := shared_vertex_count X gp.2
  rw [n, show Nat.choose 37 3 = 7770 by decide] at h
  omega
