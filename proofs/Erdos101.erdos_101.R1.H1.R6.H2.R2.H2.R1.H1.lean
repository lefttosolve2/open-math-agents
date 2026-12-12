import OMAReductions.R_Erdos101_erdos_101_R1_H1_R6_H2_R2_H2_R1

-- Credit: @NathanNT
open Finset EuclideanGeometry
namespace PencilCuts
private abbrev Line := AffineSubspace ℝ ℝ²

-- Partition the distinct first coordinates by rank.
private lemma partition_x (S : Finset ℝ) (k m : ℕ) (hk : 0 < k) (hm : 0 < m)
    (hs : S.card < m*k) :
    ∃ (b : ℝ → Fin k) (cut : Fin k → ℝ),
      (∀ j, (S.filter fun x => b x = j).card ≤ m) ∧
      ∀ x ∈ S, ∀ y ∈ S, y ≤ cut (b x) ↔ b y ≤ b x := by
  classical
  let r (x : ℝ) := (S.filter fun y => y ≤ x).card
  have hr {x : ℝ} (hx : x ∈ S) : r x / m < k := by
    rw [Nat.div_lt_iff_lt_mul hm,mul_comm]
    exact lt_of_le_of_lt (card_le_card (filter_subset _ _)) hs
  let b (x : ℝ) : Fin k := if hx : x ∈ S then ⟨r x / m,hr hx⟩ else ⟨0,hk⟩
  have hb (x : ℝ) (hx : x ∈ S) : (b x).val = r x / m := by simp [b,hx]
  have mono {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) (h : x ≤ y) : b x ≤ b y := by
    rw [Fin.le_def,hb x hx,hb y hy]
    exact Nat.div_le_div_right (card_le_card (fun _ hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.trans h⟩))
  have strict {x y : ℝ} (hy : y ∈ S) (h : x < y) : r x < r y := by
    apply card_lt_card
    refine ⟨fun _ hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.trans h.le⟩,?_⟩
    exact fun h' => h.not_ge (mem_filter.mp (h' (mem_filter.mpr ⟨hy,le_rfl⟩))).2
  let W (j : Fin k) := S.filter fun y => b y ≤ j
  let cut (j : Fin k) := if h : (W j).Nonempty then (W j).max' h else 0
  refine ⟨b,cut,?_,?_⟩
  · intro j
    rw [← card_range m]
    apply card_le_card_of_injOn (fun x => r x % m) (fun _ _ => mem_range.mpr (Nat.mod_lt _ hm))
    intro x hx y hy he
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    change r x % m = r y % m at he
    have eq := congrArg Fin.val (hx'.trans hy'.symm)
    rw [hb x hx,hb y hy] at eq
    have same : r x = r y := by
      calc
        r x = r x % m + m * (r x / m) := (Nat.mod_add_div _ _).symm
        _ = r y := by rw [he,eq,Nat.mod_add_div]
    exact le_antisymm (le_of_not_gt (fun h => (strict hx h).ne same.symm))
      (le_of_not_gt (fun h => (strict hy h).ne same))
  intro x hx y hy
  have hw : (W (b x)).Nonempty := ⟨x,mem_filter.mpr ⟨hx,le_rfl⟩⟩
  rw [show cut (b x) = (W (b x)).max' hw by simp [cut,hw]]
  constructor
  · intro h
    obtain ⟨hz,hz'⟩ := mem_filter.mp (max'_mem (W (b x)) hw)
    exact (mono hy hz h).trans hz'
  exact fun h => le_max' _ _ (mem_filter.mpr ⟨hy,h⟩)

private lemma pigeon {α β : Type} [Fintype β] [DecidableEq β] (S : Finset α)
    (f : α → β) (d : ℝ) (h : d * Fintype.card β < S.card) :
    ∃ j, d < ((S.filter fun x => f x = j).card : ℝ) := by
  by_contra! h'
  have he : S.card = ∑ j : β, (S.filter fun x => f x = j).card :=
    card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  rw [he,Nat.cast_sum] at h
  apply h.not_ge
  calc
    _ ≤ ∑ _j : β, d := sum_le_sum (fun j _ => h' j)
    _ = _ := by simp [mul_comm]


private lemma gap (S : Finset ℝ) (x : ℝ) :
    ∃ c : ℝ, x < c ∧ ∀ y ∈ S, x < y → c < y := by
  let V := S.filter fun y => x < y
  by_cases h : V.Nonempty
  · have hh : x < V.min' h := (mem_filter.mp (min'_mem _ _)).2
    refine ⟨(x + V.min' h) / 2,by linarith,?_⟩
    intro y hy hn
    have := min'_le V y (mem_filter.mpr ⟨hy,hn⟩)
    linarith
  exact ⟨x+1,by linarith,fun y hy hn => (h ⟨y,mem_filter.mpr ⟨hy,hn⟩⟩).elim⟩

open scoped Classical in
private lemma card4 (U : Finset ℝ²) (L : Line) (hl : L ∈ linesWithPointsFor 4 (U : Set ℝ²)) :
    (U.filter fun x => x ∈ L).card = 4 := by
  have hh := hl.2
  have he : ((L : Set ℝ²) ∩ ↑U) = (↑(U.filter fun x => x ∈ L) : Set ℝ²) := by
    ext x
    simp [and_comm]
  rwa [he,Set.ncard_coe_finset] at hh

private lemma through {U : Finset ℝ²} {L : Line} (hl : L ∈ linesWithPointsFor 4 (U : Set ℝ²))
    {x y : ℝ²} (hx : x ∈ L) (hy : y ∈ L) (hn : x ≠ y) : line[ℝ,x,y] = L := by
  obtain ⟨a,_,b,_,_,he⟩ := hl.1
  rw [← he] at hx hy ⊢
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hx hy hn

private def collision {k : ℕ} (b : ℝ → Fin k) (U : Finset ℝ²) (L : Line) :=
  ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ b (x 0) = b (y 0) ∧ x ∈ L ∧ y ∈ L

open scoped Classical in
private noncomputable def loss {k : ℕ} (b : ℝ → Fin k) (U : Finset ℝ²)
    (F : ℝ² → Finset Line) (q : ℝ²) := (F q).filter (collision b U)

private lemma charge {k m : ℕ} (U Q : Finset ℝ²) (F : ℝ² → Finset Line) (b : ℝ → Fin k)
    (size : ∀ j, ((U.image fun x => x 0).filter fun x => b x = j).card ≤ m)
    (col : ∀ x : ℝ, (U.filter fun q => q 0 = x).card ≤ 3) (sub : Q ⊆ U)
    (lines : ∀ q ∈ Q, ∀ L ∈ F q, q ∈ L ∧ L ∈ linesWithPointsFor 4 (U : Set ℝ²)) :
    ∑ q ∈ Q, (loss b U F q).card ≤ 12 * m * U.card := by
  classical
  let K := (U ×ˢ U).filter fun t => t.1 ≠ t.2 ∧ b (t.1 0) = b (t.2 0)
  have bound : K.card ≤ 3 * m * U.card := by
    refine card_le_mul_card_image_of_maps_to (f := Prod.fst)
      (fun t ht => (mem_product.mp (mem_filter.mp ht).1).1) _ ?_
    intro x _
    let C := U.filter fun y => b (y 0) = b (x 0)
    have hc : C.card ≤ 3 * m := by
      have hmap (y : ℝ²) (hy : y ∈ C) :
          y 0 ∈ (U.image fun p => p 0).filter fun u => b u = b (x 0) :=
        mem_filter.mpr ⟨mem_image_of_mem (fun p : ℝ² => p 0) (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
      refine le_trans (card_le_mul_card_image_of_maps_to (f := fun y : ℝ² => y 0) hmap 3 ?_)
        (Nat.mul_le_mul_left 3 (size _))
      intro u _
      refine (card_le_card ?_).trans (col u)
      exact fun _ h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
    refine le_trans (card_le_card_of_injOn Prod.snd ?_ ?_) hc
    · intro t ht
      obtain ⟨ht,he⟩ := mem_filter.mp ht
      obtain ⟨ht,_,hb⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨(mem_product.mp ht).2,hb.symm.trans (congrArg (fun x : ℝ² => b (x 0)) he)⟩
    intro u hu v hv he
    exact Prod.ext ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm) he
  let S := Q.sigma (loss b U F)
  have pick (i : ↥S) : ∃ t ∈ K, i.val.2 = line[ℝ,t.1,t.2] := by
    obtain ⟨hq,hL⟩ := mem_sigma.mp i.property
    obtain ⟨hF,x,hx,y,hy,hn,hb,h₁,h₂⟩ := mem_filter.mp hL
    exact ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hn,hb⟩,
      (through (lines _ hq _ hF).2 h₁ h₂ hn).symm⟩
  choose t tk eq using pick
  have count (z : ℝ² × ℝ²) (_ : z ∈ K) :
      (S.attach.filter fun i => t i = z).card ≤ 4 := by
    let V := S.attach.filter fun i => t i = z
    let L := line[ℝ,z.1,z.2]
    have same (i : ↥S) (hi : i ∈ V) : i.val.2 = L := by rw [eq i,(mem_filter.mp hi).2]
    have facts (i : ↥S) (hi : i ∈ V) :
        i.val.1 ∈ U ∧ i.val.1 ∈ L ∧ L ∈ linesWithPointsFor 4 (U : Set ℝ²) := by
      obtain ⟨hq,hL⟩ := mem_sigma.mp i.property
      rw [← same i hi]
      exact ⟨sub hq,lines _ hq _ (mem_filter.mp hL).1⟩
    by_cases h : V.Nonempty
    swap
    · change V.card ≤ _
      simp [not_nonempty_iff_eq_empty.mp h]
    obtain ⟨i,hi⟩ := h
    rw [← card4 U L (facts i hi).2.2]
    apply card_le_card_of_injOn (fun j : ↥S => j.val.1)
    · exact fun j hj => mem_filter.mpr ⟨(facts j hj).1,(facts j hj).2.1⟩
    intro j hj l hl he
    exact Subtype.ext (Sigma.ext he (heq_of_eq ((same j hj).trans (same l hl).symm)))
  rw [← card_sigma,← card_attach]
  exact (card_le_mul_card_image_of_maps_to (fun i _ => tk i) 4 count).trans
    ((Nat.mul_le_mul_left 4 bound).trans (by ring_nf; exact le_rfl))

private def strips (U : Finset ℝ²) (L : Line) (x y z : ℝ) :=
  x < y ∧ y < z ∧
  (∃ a ∈ U, a ∈ L ∧ a 0 < x) ∧
  (∃ a ∈ U, a ∈ L ∧ x < a 0 ∧ a 0 < y) ∧
  (∃ a ∈ U, a ∈ L ∧ y < a 0 ∧ a 0 < z) ∧
  (∃ a ∈ U, a ∈ L ∧ z < a 0)

private lemma split {k : ℕ} (U : Finset ℝ²) (b : ℝ → Fin k) (c : Fin k → ℝ)
    (lt : ∀ u ∈ U, u 0 < c (b (u 0)))
    (gt : ∀ u ∈ U, ∀ v ∈ U, b (u 0) < b (v 0) → c (b (u 0)) < v 0)
    (L : Line) (hl : L ∈ linesWithPointsFor 4 (U : Set ℝ²)) (h : ¬ collision b U L) :
    ∃ j : Fin k × Fin k × Fin k, strips U L (c j.1) (c j.2.1) (c j.2.2) := by
  classical
  let V := U.filter fun p => p ∈ L
  let W := V.image fun p => b (p 0)
  have inj : Set.InjOn (fun p : ℝ² => b (p 0)) V := by
    intro x hx y hy he
    by_contra hn
    obtain ⟨hx,h₁⟩ := mem_filter.mp hx
    obtain ⟨hy,h₂⟩ := mem_filter.mp hy
    exact h ⟨x,hx,y,hy,hn,he,h₁,h₂⟩
  have size : W.card = 4 := (card_image_of_injOn inj).trans (card4 _ _ hl)
  let j := W.orderEmbOfFin size
  have pt (i : Fin 4) : ∃ p ∈ U, p ∈ L ∧ b (p 0) = j i := by
    obtain ⟨x,hx,he⟩ := mem_image.mp (show j i ∈ W from W.orderEmbOfFin_mem size i)
    exact ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2,he⟩
  choose p pu pl pb using pt
  have lo (i : Fin 4) : p i 0 < c (j i) := by rw [← pb]; exact lt _ (pu i)
  have hi (i m : Fin 4) (hm : i < m) : c (j i) < p m 0 := by
    rw [← pb]
    apply gt _ (pu i) _ (pu m)
    rw [pb,pb]
    exact j.strictMono hm
  exact ⟨(j 0,j 1,j 2),(hi 0 1 (by decide)).trans (lo 1),(hi 1 2 (by decide)).trans (lo 2),
    ⟨p 0,pu 0,pl 0,lo 0⟩,⟨p 1,pu 1,pl 1,hi 0 1 (by decide),lo 1⟩,
    ⟨p 2,pu 2,pl 2,hi 1 2 (by decide),lo 2⟩,⟨p 3,pu 3,pl 3,hi 2 3 (by decide)⟩⟩

end PencilCuts
open PencilCuts

set_option maxHeartbeats 2600000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R2_H2_R1.H1 := by
  classical
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_gt (96 / ε^2)
  have hk0 : 0 < k := by exact_mod_cast (show (0:ℝ) < k from lt_trans (by positivity) hk)
  let _ : NeZero k := ⟨hk0.ne'⟩
  let J := Fin k × Fin k × Fin k
  let M := (Fintype.card J : ℝ) + 1
  have hm0 : 0 < M := by unfold M; positivity
  let η := (ε / 2) / M
  refine ⟨η,by unfold η; positivity,k,?_⟩
  intro U Q hn _ sub dense richAll col
  let n := U.card
  let m := n / k + 1
  have hn0 := hk0.trans_le hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn0
  have hm : 0 < m := Nat.succ_pos _
  let δ := ε / 2 * n
  have hδ : 0 < δ := by unfold δ; positivity
  have small : (12 : ℝ) * m * n < δ^2 := by
    have hc : (m : ℝ) * k ≤ 2 * (n : ℝ) := by
      exact_mod_cast (show m * k ≤ 2 * n by
        unfold m
        rw [Nat.add_mul,one_mul]
        have := Nat.div_mul_le_self n k
        omega)
    have h₁ := (div_lt_iff₀ (by positivity : 0 < ε^2)).mp hk
    have h₂ : 48 * (m : ℝ) < ε^2 * n := by
      apply lt_of_mul_lt_mul_left _ (show (0 : ℝ) ≤ k by positivity)
      nlinarith [mul_lt_mul_of_pos_right h₁ hn']
    unfold δ
    nlinarith [mul_lt_mul_of_pos_right h₂ hn']
  let S := U.image fun p => p 0
  have hs : S.card < m*k := by
    apply lt_of_le_of_lt card_image_le
    exact (Nat.div_lt_iff_lt_mul hk0).mp (Nat.lt_succ_self _)
  obtain ⟨b,cut,size,ord⟩ := partition_x _ k m hk0 hm hs
  choose c clo chi using fun i => gap S (cut i)
  have incl (u : ℝ²) (hu : u ∈ U) : u 0 ∈ S := mem_image_of_mem (fun p : ℝ² => p 0) hu
  have lt (u : ℝ²) (hu : u ∈ U) : u 0 < c (b (u 0)) :=
    lt_of_le_of_lt ((ord _ (incl _ hu) _ (incl _ hu)).mpr le_rfl) (clo _)
  have gt (u : ℝ²) (hu : u ∈ U) (v : ℝ²) (hv : v ∈ U) (h : b (u 0) < b (v 0)) :
      c (b (u 0)) < v 0 :=
    chi _ _ (incl v hv) (lt_of_not_ge (fun hh => h.not_ge ((ord _ (incl u hu) _ (incl v hv)).mp hh)))
  choose! F deg lines using richAll
  let bad := Q.filter fun q => δ ≤ ((loss b U F q).card : ℝ)
  have few : (bad.card : ℝ) < δ := by
    apply lt_of_mul_lt_mul_right _ hδ.le
    calc
      _ = ∑ _q ∈ bad, δ := by simp
      _ ≤ ∑ q ∈ bad, ((loss b U F q).card : ℝ) := sum_le_sum (fun q hq => (mem_filter.mp hq).2)
      _ ≤ ∑ q ∈ Q, ((loss b U F q).card : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ 12 * (m : ℝ) * n := by
        rw [← Nat.cast_sum]
        exact_mod_cast charge U Q F b size (col 0) sub lines
      _ < δ * δ := by rwa [← sq]
  let X := Q \ bad
  have many : δ < (X.card : ℝ) := by
    have hh : (X.card : ℝ) + bad.card = (Q.card : ℝ) := by
      exact_mod_cast (show X.card + bad.card = Q.card from card_sdiff_add_card_eq_card (filter_subset _ _))
    change ε * n ≤ (Q.card : ℝ) at dense
    unfold δ at few ⊢
    linarith
  have budget : η * n * (Fintype.card J : ℝ) ≤ δ := by
    have hz : 0 < η := by unfold η; positivity
    calc
      _ ≤ η * n * M := mul_le_mul_of_nonneg_left (by unfold M; linarith) (by positivity)
      _ = δ := by unfold η δ; field_simp
  have family (q : ℝ²) (hq : q ∈ X) :
      ∃ (j : J) (A : Finset Line), η * n < A.card ∧
        ∀ L ∈ A, q ∈ L ∧ L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
          strips U L (c j.1) (c j.2.1) (c j.2.2) := by
    obtain ⟨hQ,hb⟩ := mem_sdiff.mp hq
    let V := F q \ loss b U F q
    have hV : δ < (V.card : ℝ) := by
      have hh : ((loss b U F q).card : ℝ) < δ := by
        by_contra! h
        exact hb (mem_filter.mpr ⟨hQ,h⟩)
      have eq : (V.card : ℝ) + (loss b U F q).card = ((F q).card : ℝ) := by
        exact_mod_cast (show V.card + (loss b U F q).card = (F q).card from
          card_sdiff_add_card_eq_card (filter_subset _ _))
      have he : ε * n ≤ ((F q).card : ℝ) := deg q hQ
      unfold δ at hh ⊢
      linarith
    have rep (L : Line) (hL : L ∈ V) :
        ∃ j : J, strips U L (c j.1) (c j.2.1) (c j.2.2) := by
      obtain ⟨hF,hn'⟩ := mem_sdiff.mp hL
      exact PencilCuts.split _ b c lt gt L (lines _ hQ _ hF).2
        (fun h => hn' (mem_filter.mpr ⟨hF,h⟩))
    choose! f hf using rep
    obtain ⟨j,hj⟩ := pigeon V f (η * n) (budget.trans_lt hV)
    refine ⟨j,_,hj,?_⟩
    intro L hL
    obtain ⟨hL,he⟩ := mem_filter.mp hL
    obtain ⟨hp,hr⟩ := lines _ hQ _ (mem_sdiff.mp hL).1
    exact ⟨hp,hr,he ▸ hf _ hL⟩
  choose! j A large good using family
  obtain ⟨i,hi⟩ := pigeon X j (η * n) (budget.trans_lt many)
  let D := X.filter fun q => j q = i
  have pos : 0 < (D.card : ℝ) := lt_trans (by unfold η; positivity) hi
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < D.card by exact_mod_cast pos)
  have hq' := (mem_filter.mp hq).1
  have pos' : 0 < ((A q).card : ℝ) := lt_trans (by unfold η; positivity) (large q hq')
  obtain ⟨L,hL⟩ := card_pos.mp (show 0 < (A q).card by exact_mod_cast pos')
  have hh := (good _ hq' L hL).2.2
  rw [(mem_filter.mp hq).2] at hh
  refine ⟨c i.1,c i.2.1,c i.2.2,hh.1,hh.2.1,D,?_,hi.le,?_⟩
  · exact fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).1
  intro p h
  obtain ⟨hX,he⟩ := mem_filter.mp h
  refine ⟨A p,(large p hX).le,?_⟩
  intro l hl
  obtain ⟨hp,hr,hst⟩ := good _ hX l hl
  rw [he] at hst
  exact ⟨hp,hr,hst.2.2⟩
