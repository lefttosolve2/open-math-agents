import OMAStatements.S_mo_36071
import Mathlib

open OMA.S_mo_36071 Finset

namespace M36

variable {M : ℕ}

lemma mem_P {s : Finset (Fin M)} {f : Equiv.Perm (Fin M)} :
    f ∈ permsOfFinset s ↔ ∀ x, f x ≠ x → x ∈ s := by
  rw [mem_perms_of_finset_iff]

def prodF (ss : List (Finset (Fin M))) : ℕ := (ss.map fun s => s.card.factorial).prod

lemma mass_advance (s : Finset (Fin M)) (q : Histogram M) :
    mass (advance s q) = s.card.factorial * mass q := by
  unfold mass advance
  rw [Finset.sum_comm]
  have : ∀ h : Equiv.Perm (Fin M), ∑ g, q (h⁻¹ * g) = ∑ g, q g := fun h =>
    Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ (fun g => rfl)
  simp only [this, Finset.sum_const, card_perms_of_finset, smul_eq_mul]

lemma mass_start : mass (start M) = 1 := by
  unfold mass start; simp

lemma mass_law (ss : List (Finset (Fin M))) : mass (law ss) = prodF ss := by
  induction ss with
  | nil => simp [law, mass_start, prodF]
  | cons s ss ih => simp [law, mass_advance, ih, prodF]

lemma P_fix {s : Finset (Fin M)} {h : Equiv.Perm (Fin M)} (hh : h ∈ permsOfFinset s)
    {z : Fin M} (hz : z ∉ s) : h z = z := by
  by_contra hc; exact hz (mem_P.1 hh z hc)

lemma P_mem {s : Finset (Fin M)} {h : Equiv.Perm (Fin M)} (hh : h ∈ permsOfFinset s)
    {z : Fin M} (hz : z ∈ s) : h z ∈ s := by
  by_contra hc
  have := P_fix hh hc
  exact hc (by rw [h.injective this]; exact hz)

lemma P_mul {s : Finset (Fin M)} {f g : Equiv.Perm (Fin M)} (hf : f ∈ permsOfFinset s)
    (hg : g ∈ permsOfFinset s) : f * g ∈ permsOfFinset s := by
  rw [mem_P]; intro x hx
  by_cases hgx : g x = x
  · rw [Equiv.Perm.mul_apply, hgx] at hx; exact mem_P.1 hf x hx
  · exact mem_P.1 hg x hgx

lemma swap_P {s : Finset (Fin M)} {y y' : Fin M} (hy : y ∈ s) (hy' : y' ∈ s) :
    Equiv.swap y y' ∈ permsOfFinset s := by
  rw [mem_P]; intro x hx
  by_cases h1 : x = y
  · rw [h1]; exact hy
  by_cases h2 : x = y'
  · rw [h2]; exact hy'
  exact absurd (Equiv.swap_apply_of_ne_of_ne h1 h2) hx

def cnt (s : Finset (Fin M)) (z y : Fin M) : ℕ := ((permsOfFinset s).filter fun h => h z = y).card

lemma cnt_swap {s : Finset (Fin M)} {z y y' : Fin M} (hy : y ∈ s) (hy' : y' ∈ s) :
    cnt s z y = cnt s z y' := by
  unfold cnt
  apply Finset.card_bij (fun h _ => Equiv.swap y y' * h)
  · intro h hh
    simp only [Finset.mem_filter] at hh ⊢
    refine ⟨P_mul (swap_P hy hy') hh.1, ?_⟩
    rw [Equiv.Perm.mul_apply, hh.2, Equiv.swap_apply_left]
  · intro a _ b _ hab; exact mul_left_cancel hab
  · intro h hh
    simp only [Finset.mem_filter] at hh
    refine ⟨Equiv.swap y y' * h, ?_, ?_⟩
    · simp only [Finset.mem_filter]
      refine ⟨P_mul (swap_P hy hy') hh.1, ?_⟩
      rw [Equiv.Perm.mul_apply, hh.2, Equiv.swap_apply_right]
    · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]

lemma cnt_in {s : Finset (Fin M)} {z y : Fin M} (hz : z ∈ s) (hy : y ∈ s) :
    cnt s z y = (s.card - 1).factorial := by
  have hsum : ∑ y' ∈ s, cnt s z y' = s.card.factorial := by
    rw [← card_perms_of_finset s]
    unfold cnt
    rw [Finset.card_eq_sum_card_fiberwise (f := fun h => h z) (t := s)]
    intro h hh; exact P_mem hh hz
  have : ∑ y' ∈ s, cnt s z y' = s.card * cnt s z y := by
    rw [Finset.sum_congr rfl (fun y' hy' => cnt_swap (z := z) hy' hy), Finset.sum_const,
      smul_eq_mul]
  have hpos : 0 < s.card := Finset.card_pos.2 ⟨z, hz⟩
  rw [this, ← Nat.mul_factorial_pred hpos.ne'] at hsum
  exact Nat.eq_of_mul_eq_mul_left hpos hsum

lemma cnt_out_z {s : Finset (Fin M)} {z y : Fin M} (hz : z ∉ s) :
    cnt s z y = if z = y then s.card.factorial else 0 := by
  unfold cnt
  split_ifs with hzy
  · rw [← card_perms_of_finset s]; congr 1
    apply Finset.filter_true_of_mem
    intro h hh; rw [P_fix hh hz, hzy]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro h hh; rw [P_fix hh hz]; exact hzy

lemma cnt_out_y {s : Finset (Fin M)} {z y : Fin M} (hz : z ∈ s) (hy : y ∉ s) :
    cnt s z y = 0 := by
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro h hh he; exact hy (he ▸ P_mem hh hz)

end M36

namespace M36
open OMA.S_mo_36071 Finset
variable {M : ℕ}

def pos (q : Histogram M) (x y : Fin M) : ℕ :=
  ∑ g : Equiv.Perm (Fin M), if g x = y then q g else 0

def T (s : Finset (Fin M)) (φ : Fin M → ℕ) (y : Fin M) : ℕ :=
  if y ∈ s then (s.card - 1).factorial * ∑ z ∈ s, φ z else s.card.factorial * φ y

lemma pos_advance_aux (s : Finset (Fin M)) (q : Histogram M) (x y : Fin M) :
    pos (advance s q) x y = ∑ f : Equiv.Perm (Fin M), q f * cnt s (f x) y := by
  unfold pos advance cnt
  simp_rw [← Finset.sum_filter]
  rw [Finset.sum_comm]
  have : ∀ h ∈ permsOfFinset s, ∑ g ∈ univ.filter (fun g : Equiv.Perm (Fin M) => g x = y),
      q (h⁻¹ * g) = ∑ f : Equiv.Perm (Fin M), if h (f x) = y then q f else 0 := by
    intro h _
    rw [Finset.sum_filter]
    exact Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ (fun g => by
      simp [Equiv.Perm.mul_apply])
  rw [Finset.sum_congr rfl this, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]

lemma pos_advance (s : Finset (Fin M)) (q : Histogram M) (x : Fin M) :
    pos (advance s q) x = T s (pos q x) := by
  funext y
  rw [pos_advance_aux]
  unfold T
  split_ifs with hy
  · have : ∀ f : Equiv.Perm (Fin M), q f * cnt s (f x) y =
        (s.card - 1).factorial * ∑ z ∈ s, if f x = z then q f else 0 := by
      intro f
      by_cases hf : f x ∈ s
      · rw [cnt_in hf hy, Finset.sum_ite_eq s (f x), if_pos hf, mul_comm]
      · rw [cnt_out_z hf, if_neg (fun h => hf (by rw [h]; exact hy)), mul_zero]
        rw [Finset.sum_eq_zero]; · simp
        intro z hz; rw [if_neg]; rintro rfl; exact hf hz
    rw [Finset.sum_congr rfl (fun f _ => this f), ← Finset.mul_sum, Finset.sum_comm]
    rfl
  · unfold pos; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    by_cases hf : f x ∈ s
    · rw [cnt_out_y hf hy, if_neg (fun h => hy (by rw [← h]; exact hf))]; simp
    · rw [cnt_out_z hf]
      split_ifs <;> simp [mul_comm]

lemma pos_start (x : Fin M) : pos (start M) x = fun y => if x = y then 1 else 0 := by
  funext y; unfold pos start
  rw [Finset.sum_eq_single 1]
  · simp
  · intro g _ hg; simp [hg]
  · simp

def delta (x : Fin M) : Fin M → ℕ := fun y => if x = y then 1 else 0

lemma pos_law (ss : List (Finset (Fin M))) (x : Fin M) :
    pos (law ss) x = ss.foldr T (delta x) := by
  induction ss with
  | nil => simp [law, pos_start]; rfl
  | cons s ss ih => simp [law, pos_advance, ih]

lemma balanced1_iff (q : Histogram M) :
    balanced 1 q ↔ ∀ x y, M * pos q x y = mass q := by
  unfold balanced fiber pos
  constructor
  · intro h x y
    have := h ![x] ![y] (fun i j _ => Subsingleton.elim i j) (fun i j _ => Subsingleton.elim i j)
    simpa [Nat.descFactorial_one] using this
  · intro h a b _ _
    have := h (a 0) (b 0)
    have e : ∀ g : Equiv.Perm (Fin M), (∀ i : Fin 1, g (a i) = b i) ↔ g (a 0) = b 0 := by
      intro g; constructor
      · intro hg; exact hg 0
      · intro hg i; rw [Subsingleton.elim i 0]; exact hg
    simp only [e, Nat.descFactorial_one]; exact this

end M36

namespace M36
open OMA.S_mo_36071 Finset

lemma T_out {M : ℕ} {s : Finset (Fin M)} {y : Fin M} (φ : Fin M → ℕ) (hy : y ∉ s) :
    T s φ y = s.card.factorial * φ y := by
  unfold T; rw [if_neg hy]

lemma foldr_out {M : ℕ} (L : List (Finset (Fin M))) (φ : Fin M → ℕ) (y : Fin M)
    (hy : ∀ s ∈ L, y ∉ s) : L.foldr T φ y = prodF L * φ y := by
  induction L with
  | nil => simp [prodF]
  | cons s L ih =>
    simp only [List.foldr_cons]
    rw [T_out _ (hy s (by simp)), ih (fun t ht => hy t (by simp [ht]))]
    simp [prodF, mul_assoc]

lemma T_smul {M : ℕ} (s : Finset (Fin M)) (c : ℕ) (φ : Fin M → ℕ) :
    T s (fun z => c * φ z) = fun y => c * T s φ y := by
  funext y; unfold T
  split_ifs
  · rw [← Finset.mul_sum]; ring
  · ring

lemma foldr_smul {M : ℕ} (L : List (Finset (Fin M))) (c : ℕ) (φ : Fin M → ℕ) :
    L.foldr T (fun z => c * φ z) = fun y => c * L.foldr T φ y := by
  induction L with
  | nil => rfl
  | cons s L ih => simp only [List.foldr_cons]; rw [ih, T_smul]

lemma foldr_zero {M : ℕ} (L : List (Finset (Fin M))) :
    L.foldr T (fun _ => 0) = fun _ => 0 := by
  have := foldr_smul L 0 (fun _ => 0)
  simpa using this

lemma foldr_image {m M : ℕ} (E : Fin m → Fin M) (hE : Function.Injective E)
    (L : List (Finset (Fin m))) (φ : Fin M → ℕ) :
    (fun j => (L.map (Finset.image E)).foldr T φ (E j)) = L.foldr T (φ ∘ E) := by
  induction L with
  | nil => rfl
  | cons s L ih =>
    funext j
    simp only [List.map_cons, List.foldr_cons]
    rw [← ih]
    show T (image E s) (List.foldr T φ (List.map (image E) L)) (E j) =
      T s (fun j => List.foldr T φ (List.map (image E) L) (E j)) j
    by_cases hj : j ∈ s
    · rw [T.eq_1 (image E s), T.eq_1 s, if_pos ((hE.mem_finset_image).2 hj), if_pos hj,
        Finset.card_image_of_injective _ hE, Finset.sum_image (fun a _ b _ h => hE h)]
    · rw [T.eq_1 (image E s), T.eq_1 s, if_neg (fun h => hj ((hE.mem_finset_image).1 h)),
        if_neg hj, Finset.card_image_of_injective _ hE]

lemma prodF_image {m M : ℕ} (E : Fin m → Fin M) (hE : Function.Injective E)
    (L : List (Finset (Fin m))) : prodF (L.map (Finset.image E)) = prodF L := by
  unfold prodF
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro s _
  simp [Finset.card_image_of_injective _ hE]

lemma prodF_append {M : ℕ} (L L' : List (Finset (Fin M))) :
    prodF (L ++ L') = prodF L * prodF L' := by
  simp [prodF]

lemma foldr_disj {M : ℕ} (L : List (Finset (Fin M))) (hL : L.Pairwise Disjoint)
    (φ : Fin M → ℕ) (s : Finset (Fin M)) (hs : s ∈ L) (y : Fin M) (hy : y ∈ s) :
    s.card * L.foldr T φ y = (∑ z ∈ s, φ z) * prodF L := by
  induction L with
  | nil => simp at hs
  | cons s0 L ih =>
    rw [List.pairwise_cons] at hL
    simp only [List.foldr_cons]
    by_cases hy0 : y ∈ s0
    · have hss : s = s0 := by
        rcases List.mem_cons.1 hs with h | h
        · exact h
        · exact absurd (Finset.disjoint_left.1 (hL.1 s h) hy0) (not_not.2 hy)
      subst hss
      rw [T.eq_1 s, if_pos hy0]
      have hz : ∀ z ∈ s, L.foldr T φ z = prodF L * φ z := by
        intro z hz
        apply foldr_out
        intro t ht hzt
        exact Finset.disjoint_left.1 (hL.1 t ht) hz hzt
      rw [Finset.sum_congr rfl hz, ← Finset.mul_sum]
      have hpos : 0 < s.card := Finset.card_pos.2 ⟨y, hy⟩
      have := Nat.mul_factorial_pred hpos.ne'
      simp only [prodF, List.map_cons, List.prod_cons] at *
      rw [← this]; ring
    · have hsL : s ∈ L := by
        rcases List.mem_cons.1 hs with h | h
        · exact absurd (h ▸ hy) hy0
        · exact h
      rw [T_out _ hy0]
      have := ih hL.2 hsL
      simp only [prodF, List.map_cons, List.prod_cons] at *
      calc s.card * ((s0.card).factorial * List.foldr T φ L y)
          = (s0.card).factorial * (s.card * List.foldr T φ L y) := by ring
        _ = _ := by rw [this]; ring

end M36

namespace M36
open OMA.S_mo_36071 Finset

def Ebl (p m : ℕ) (i : Fin p) (j : Fin m) : Fin (p * m) := finProdFinEquiv (i, j)

lemma Ebl_eq {p m : ℕ} {i i' : Fin p} {j j' : Fin m} :
    Ebl p m i j = Ebl p m i' j' ↔ i = i' ∧ j = j' := by
  unfold Ebl; rw [finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]

lemma Ebl_inj (p m : ℕ) (i : Fin p) : Function.Injective (Ebl p m i) := by
  intro a b h; exact (Ebl_eq.1 h).2

def Col (p m : ℕ) (j : Fin m) : Finset (Fin (p * m)) := univ.image (fun i => Ebl p m i j)

def Blk (p m : ℕ) (L : List (Finset (Fin m))) (i : Fin p) : List (Finset (Fin (p * m))) :=
  L.map (Finset.image (Ebl p m i))

def stepL (p m : ℕ) (L : List (Finset (Fin m))) : List (Finset (Fin (p * m))) :=
  (List.finRange m).map (Col p m) ++ (List.finRange p).flatMap (Blk p m L)

lemma prodF_flat (p m : ℕ) (L : List (Finset (Fin m))) (I : List (Fin p)) :
    prodF (I.flatMap (Blk p m L)) = prodF L ^ I.length := by
  induction I with
  | nil => simp [prodF]
  | cons i I ih =>
    rw [List.flatMap_cons, prodF_append, ih, Blk, prodF_image _ (Ebl_inj p m i)]
    simp [pow_succ]; ring

lemma length_flat (p m : ℕ) (L : List (Finset (Fin m))) (I : List (Fin p)) :
    (I.flatMap (Blk p m L)).length = I.length * L.length := by
  induction I with
  | nil => simp
  | cons i I ih =>
    rw [List.flatMap_cons, List.length_append, ih, Blk, List.length_map]
    simp; ring

lemma lemG (p m : ℕ) (L : List (Finset (Fin m))) (I : List (Fin p)) (hI : I.Nodup)
    (φ : Fin (p * m) → ℕ) (i : Fin p) (j : Fin m) :
    (I.flatMap (Blk p m L)).foldr T φ (Ebl p m i j) =
      if i ∈ I then prodF L ^ (I.length - 1) * L.foldr T (φ ∘ Ebl p m i) j
      else prodF L ^ I.length * φ (Ebl p m i j) := by
  induction I generalizing j with
  | nil => simp
  | cons i1 I ih =>
    rw [List.nodup_cons] at hI
    rw [List.flatMap_cons, List.foldr_append]
    by_cases hi : i = i1
    · subst hi
      have h1 : (L.map (Finset.image (Ebl p m i))).foldr T ((I.flatMap (Blk p m L)).foldr T φ)
          (Ebl p m i j) = L.foldr T (((I.flatMap (Blk p m L)).foldr T φ) ∘ Ebl p m i) j :=
        congrFun (foldr_image (Ebl p m i) (Ebl_inj p m i) L
          ((I.flatMap (Blk p m L)).foldr T φ)) j
      rw [Blk, h1]
      have h2 : ((I.flatMap (Blk p m L)).foldr T φ) ∘ Ebl p m i =
          fun j' => prodF L ^ I.length * (φ ∘ Ebl p m i) j' := by
        funext j'; simp only [Function.comp]; rw [ih hI.2, if_neg hI.1]
      rw [h2, foldr_smul, if_pos List.mem_cons_self]
      simp
    · have hout : ∀ s ∈ Blk p m L i1, Ebl p m i j ∉ s := by
        intro s hs hmem
        simp only [Blk, List.mem_map] at hs
        obtain ⟨t, _, rfl⟩ := hs
        rw [Finset.mem_image] at hmem
        obtain ⟨a, _, ha⟩ := hmem
        exact hi (Ebl_eq.1 ha).1.symm
      rw [foldr_out _ _ _ hout, Blk, prodF_image _ (Ebl_inj p m i1), ih hI.2]
      have hmem : (i ∈ i1 :: I) ↔ i ∈ I := by simp [hi]
      by_cases hiI : i ∈ I
      · rw [if_pos hiI, if_pos (hmem.2 hiI)]
        obtain ⟨k, hk⟩ : ∃ k, I.length = k + 1 :=
          ⟨I.length - 1, by have := List.length_pos_of_mem hiI; omega⟩
        simp only [List.length_cons, hk, Nat.add_sub_cancel]
        ring
      · rw [if_neg hiI, if_neg (fun h => hiI (hmem.1 h))]
        simp only [List.length_cons]
        ring

lemma col_disj (p m : ℕ) : ((List.finRange m).map (Col p m)).Pairwise Disjoint := by
  rw [List.pairwise_map]
  apply (List.nodup_finRange m).pairwise_of_forall_ne
  intro a _ b _ hab
  rw [Finset.disjoint_left]
  intro z hza hzb
  simp only [Col, Finset.mem_image, Finset.mem_univ, true_and] at hza hzb
  obtain ⟨i, rfl⟩ := hza
  obtain ⟨i', h⟩ := hzb
  exact hab (Ebl_eq.1 h).2.symm

lemma card_col (p m : ℕ) (j : Fin m) : (Col p m j).card = p := by
  unfold Col
  rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro a b h; exact (Ebl_eq.1 h).1

lemma step_unif (p m : ℕ) (L : List (Finset (Fin m)))
    (hU : ∀ x y, m * L.foldr T (delta x) y = prodF L) :
    ∀ x y, (p * m) * (stepL p m L).foldr T (delta x) y = prodF (stepL p m L) := by
  intro x y
  obtain ⟨⟨i0, j0⟩, rfl⟩ : ∃ ij : Fin p × Fin m, Ebl p m ij.1 ij.2 = x :=
    ⟨finProdFinEquiv.symm x, by unfold Ebl; exact finProdFinEquiv.apply_symm_apply x⟩
  obtain ⟨⟨i1, j1⟩, rfl⟩ : ∃ ij : Fin p × Fin m, Ebl p m ij.1 ij.2 = y :=
    ⟨finProdFinEquiv.symm y, by unfold Ebl; exact finProdFinEquiv.apply_symm_apply y⟩
  simp only
  set ψ := ((List.finRange p).flatMap (Blk p m L)).foldr T (delta (Ebl p m i0 j0)) with hψdef
  have hψ : ∀ i j, ψ (Ebl p m i j) =
      if i = i0 then prodF L ^ (p - 1) * L.foldr T (delta j0) j else 0 := by
    intro i j
    rw [hψdef, lemG _ _ _ _ (List.nodup_finRange p), if_pos (List.mem_finRange i),
      List.length_finRange]
    split_ifs with h
    · subst h
      have : delta (Ebl p m i j0) ∘ Ebl p m i = delta j0 := by
        funext j'
        simp only [delta, Function.comp, Ebl_eq, true_and]
      rw [this]
    · have : delta (Ebl p m i0 j0) ∘ Ebl p m i = fun _ => 0 := by
        funext j'
        simp only [delta, Function.comp, Ebl_eq]
        rw [if_neg]; rintro ⟨h1, _⟩; exact h (h1.symm)
      rw [this, foldr_zero, mul_zero]
  unfold stepL
  rw [List.foldr_append, ← hψdef]
  have hD := foldr_disj ((List.finRange m).map (Col p m)) (col_disj p m) ψ (Col p m j1)
    (List.mem_map.2 ⟨j1, List.mem_finRange j1, rfl⟩) (Ebl p m i1 j1)
    (by simp [Col])
  rw [card_col] at hD
  have hsum : ∑ z ∈ Col p m j1, ψ z = prodF L ^ (p - 1) * L.foldr T (delta j0) j1 := by
    unfold Col
    rw [Finset.sum_image (fun a _ b _ h => (Ebl_eq.1 h).1)]
    simp only [hψ]
    rw [Finset.sum_ite_eq' univ i0]; simp
  rw [hsum] at hD
  have hU' := hU j0 j1
  rw [prodF_append, prodF_flat, List.length_finRange]
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by have := i0.2; omega⟩
  simp only [Nat.add_sub_cancel] at hD
  set F := List.foldr T ψ (List.map (Col (p' + 1) m) (List.finRange m)) (Ebl (p' + 1) m i1 j1)
  set W := List.foldr T (delta j0) L j1
  calc (p' + 1) * m * F = m * ((p' + 1) * F) := by ring
    _ = m * (prodF L ^ p' * W * prodF (List.map (Col (p' + 1) m) (List.finRange m))) := by
        rw [hD]
    _ = prodF L ^ p' * (m * W) * prodF (List.map (Col (p' + 1) m) (List.finRange m)) := by ring
    _ = _ := by rw [hU']; ring

lemma step_legal (p m n : ℕ) (L : List (Finset (Fin m))) (hp : p ≤ n) (hL : legal n L) :
    legal n (stepL p m L) := by
  intro s hs
  unfold stepL at hs
  rcases List.mem_append.1 hs with h | h
  · obtain ⟨j, _, rfl⟩ := List.mem_map.1 h
    rw [card_col]; exact hp
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.1 h
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hi
    rw [Finset.card_image_of_injective _ (Ebl_inj p m i)]
    exact hL t ht

lemma step_length (p m : ℕ) (L : List (Finset (Fin m))) :
    (stepL p m L).length = m + p * L.length := by
  unfold stepL
  rw [List.length_append, List.length_map, List.length_finRange, length_flat,
    List.length_finRange]

end M36

namespace M36
open OMA.S_mo_36071 Finset

lemma legal_cons {M n : ℕ} (s : Finset (Fin M)) (ss : List (Finset (Fin M))) :
    legal n (s :: ss) ↔ s.card ≤ n ∧ legal n ss := by
  unfold legal; exact List.forall_mem_cons

lemma mem_reachable {M n k : ℕ} (q : Histogram M) :
    q ∈ reachable M n k ↔ ∃ ss : List (Finset (Fin M)), ss.length = k ∧ legal n ss ∧ law ss = q := by
  induction k generalizing q with
  | zero =>
    simp only [reachable, Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨[], rfl, fun s hs => by simp at hs, rfl⟩
    · rintro ⟨ss, hl, _, rfl⟩
      rw [List.length_eq_zero_iff] at hl; subst hl; rfl
  | succ k ih =>
    simp only [reachable, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Finset.mem_powerset, ih]
    constructor
    · rintro ⟨q', ⟨ss, hl, hleg, rfl⟩, s, ⟨_, hs⟩, rfl⟩
      exact ⟨s :: ss, by simp [hl], (legal_cons s ss).2 ⟨hs, hleg⟩, rfl⟩
    · rintro ⟨ss, hl, hleg, rfl⟩
      cases ss with
      | nil => simp at hl
      | cons s ss =>
        rw [legal_cons] at hleg
        exact ⟨law ss, ⟨ss, by simpa using hl, hleg.2, rfl⟩, s,
          ⟨Finset.subset_univ _, hleg.1⟩, rfl⟩

lemma P_empty {M : ℕ} : permsOfFinset (∅ : Finset (Fin M)) = {1} := by
  ext f
  rw [mem_P, Finset.mem_singleton]
  constructor
  · intro h; apply Equiv.ext; intro x; by_contra hc; exact absurd (h x hc) (Finset.notMem_empty x)
  · rintro rfl x hx; exact absurd rfl hx

lemma advance_empty {M : ℕ} (q : Histogram M) : advance ∅ q = q := by
  funext g; simp [advance, P_empty]

lemma law_pad {M : ℕ} (j : ℕ) (ss : List (Finset (Fin M))) :
    law (List.replicate j ∅ ++ ss) = law ss := by
  induction j with
  | zero => rfl
  | succ j ih => rw [List.replicate_succ, List.cons_append, law, ih, advance_empty]

lemma legal_pad {M n : ℕ} (j : ℕ) (ss : List (Finset (Fin M))) (h : legal n ss) :
    legal n (List.replicate j ∅ ++ ss) := by
  intro s hs
  rcases List.mem_append.1 hs with h1 | h1
  · rw [(List.mem_replicate.1 h1).2]; simp
  · exact h s h1

lemma testIff {M n r k : ℕ} : test M n r k = true ↔
    ∃ ss : List (Finset (Fin M)), ss.length ≤ k ∧ legal n ss ∧ balanced r (law ss) := by
  unfold test; rw [decide_eq_true_iff]
  constructor
  · rintro ⟨q, hq, hb⟩
    obtain ⟨ss, hl, hleg, rfl⟩ := (mem_reachable q).1 hq
    exact ⟨ss, hl.le, hleg, hb⟩
  · rintro ⟨ss, hl, hleg, hb⟩
    refine ⟨law (List.replicate (k - ss.length) ∅ ++ ss),
      (mem_reachable _).2 ⟨_, by simp; omega, legal_pad _ _ hleg, rfl⟩, ?_⟩
    rw [law_pad]; exact hb

def rt {M : ℕ} (u : Deck M) (q : Histogram M) : Histogram M := fun g => q (g * u)

lemma advance_rt {M : ℕ} (s : Finset (Fin M)) (u : Deck M) (q : Histogram M) :
    advance s (rt u q) = rt u (advance s q) := by
  funext g; simp [advance, rt, mul_assoc]

lemma law_conj {M : ℕ} (v : Deck M) (ss : List (Finset (Fin M))) :
    law (ss.map (Finset.image v)) = fun g => law ss (v⁻¹ * g * v) := by
  induction ss with
  | nil =>
    funext g
    simp only [List.map_nil, law, start]
    have : v⁻¹ * g * v = 1 ↔ g = 1 := by
      constructor
      · intro h
        have : g = v * (v⁻¹ * g * v) * v⁻¹ := by group
        rw [this, h]; group
      · rintro rfl; group
    simp only [this]
  | cons s ss ih =>
    funext g
    simp only [List.map_cons, law]
    rw [ih]
    unfold advance
    symm
    apply Finset.sum_nbij' (fun k => v * k * v⁻¹) (fun h => v⁻¹ * h * v)
    · intro k hk
      rw [mem_P] at hk
      rw [mem_P]
      intro x hx
      rw [Finset.mem_image]
      refine ⟨v⁻¹ x, hk _ ?_, by simp⟩
      intro hc; apply hx
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hc]; simp
    · intro h hh
      rw [mem_P] at hh
      rw [mem_P]
      intro x hx
      have : h (v x) ≠ v x := by
        intro hc; apply hx; simp [Equiv.Perm.mul_apply, hc]
      have := hh _ this
      rw [Finset.mem_image] at this
      obtain ⟨a, ha, hav⟩ := this
      rwa [v.injective hav] at ha
    · intro k _; group
    · intro h _; group
    · intro k _
      congr 1; group

lemma run_eq {M : ℕ} (ops : List (Move M)) : ∃ (ss : List (Finset (Fin M))) (u : Deck M),
    ss.length = (charges ops).length ∧ (∀ n, legal n (charges ops) → legal n ss) ∧
    run ops = rt u (law ss) := by
  induction ops with
  | nil => exact ⟨[], 1, rfl, fun _ h => h, by funext g; simp [run, law, rt]⟩
  | cons op ops ih =>
    obtain ⟨ss, u, hl, hleg, he⟩ := ih
    cases op with
    | fixed v =>
      refine ⟨ss.map (Finset.image v), u * v⁻¹, by simp [charges, hl], ?_, ?_⟩
      · intro n h s hs
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
        rw [Finset.card_image_of_injective _ v.injective]
        exact hleg n (by simpa [charges] using h) t ht
      · funext g
        simp only [run]
        rw [he]
        unfold OMA.S_mo_36071.translate rt
        rw [law_conj]
        dsimp only
        congr 1; group
    | shuffle s =>
      refine ⟨s :: ss, u, by simp [charges, hl], ?_, ?_⟩
      · intro n h
        simp only [charges] at h
        rw [legal_cons] at h ⊢
        exact ⟨h.1, hleg n h.2⟩
      · simp only [run, he, advance_rt, law]

lemma balanced_rt {M r : ℕ} (u : Deck M) (q : Histogram M) (h : balanced r (rt u q)) :
    balanced r q := by
  intro a b ha hb
  have h1 := h (fun i => u (a i)) b (fun i j hij => ha i j (u.injective hij)) hb
  have hf : fiber (rt u q) (fun i => u (a i)) b = fiber q a b := by
    unfold fiber rt
    exact Fintype.sum_equiv (Equiv.mulRight u) _ _ (fun g => by
      simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply]; exact if_congr Iff.rfl rfl rfl)
  have hm : mass (rt u q) = mass q := by
    unfold mass rt
    exact Fintype.sum_equiv (Equiv.mulRight u) _ _ (fun g => rfl)
  rw [hf, hm] at h1; exact h1

lemma charges_shuffle {M : ℕ} (ss : List (Finset (Fin M))) :
    charges (ss.map Move.shuffle) = ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp [charges, ih]

lemma run_shuffle {M : ℕ} (ss : List (Finset (Fin M))) :
    run (ss.map Move.shuffle) = law ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp [run, law, ih]

theorem part1 : ∀ M n r k, test M n r k = true ↔
      ∃ ops : List (Move M), (charges ops).length ≤ k ∧ legal n (charges ops) ∧
        balanced r (run ops) := by
  intro M n r k
  rw [testIff]
  constructor
  · rintro ⟨ss, hl, hleg, hb⟩
    exact ⟨ss.map Move.shuffle, by rw [charges_shuffle]; exact hl,
      by rw [charges_shuffle]; exact hleg, by rw [run_shuffle]; exact hb⟩
  · rintro ⟨ops, hl, hleg, hb⟩
    obtain ⟨ss, u, hl', hleg', he⟩ := run_eq ops
    exact ⟨ss, hl' ▸ hl, hleg' n hleg, balanced_rt u _ (he ▸ hb)⟩

end M36

namespace M36
open OMA.S_mo_36071 Finset

lemma balanced0 {M : ℕ} (q : Histogram M) : balanced 0 q := by
  intro a b _ _
  simp [fiber, mass]

lemma attain0 {M n : ℕ} : attainable M n 0 := ⟨[], fun s hs => by simp at hs, balanced0 _⟩

theorem part2 : ∀ M n, ∃ K, ∀ k ≥ K,
      IsGreatest {r | r ≤ M ∧ attainable M n r} (bestRank M n k) := by
  intro M n
  classical
  let Kf : ℕ → ℕ := fun r => if h : attainable M n r then (Classical.choose h).length else 0
  refine ⟨(Finset.range (M + 1)).sup Kf, fun k hk => ?_⟩
  have htest : ∀ r ∈ Finset.range (M + 1), test M n r k = true ↔ attainable M n r := by
    intro r hr; rw [testIff]; constructor
    · rintro ⟨ss, _, hleg, hb⟩; exact ⟨ss, hleg, hb⟩
    · intro h
      have hspec := Classical.choose_spec h
      refine ⟨Classical.choose h, ?_, hspec.1, hspec.2⟩
      have : Kf r = (Classical.choose h).length := by simp only [Kf, dif_pos h]
      calc _ = Kf r := this.symm
        _ ≤ _ := Finset.le_sup hr
        _ ≤ k := hk
  have hS : (Finset.range (M + 1)).filter (fun r => test M n r k) =
      (Finset.range (M + 1)).filter (fun r => attainable M n r) :=
    Finset.filter_congr (fun r hr => htest r hr)
  unfold bestRank; rw [hS]
  constructor
  · obtain ⟨r, hr, hreq⟩ := Finset.exists_mem_eq_sup
      ((Finset.range (M + 1)).filter (fun r => attainable M n r))
      ⟨0, by simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, attain0⟩⟩ id
    rw [hreq]
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    exact ⟨by simp only [id]; omega, hr.2⟩
  · rintro r ⟨hr, ha⟩
    exact Finset.le_sup (f := id) (by simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, ha⟩)

lemma cost_eq {M n r t k : ℕ}
    (hleast : IsLeast {l | ∃ ss : List (Finset (Fin M)),
      ss.length = l ∧ legal n ss ∧ balanced r (law ss)} t) (hk : t ≤ k) :
    costAtMost M n r k = some t := by
  have htest : ∀ k', test M n r k' = true ↔ t ≤ k' := by
    intro k'; rw [testIff]; constructor
    · rintro ⟨ss, hl, hleg, hb⟩; exact le_trans (hleast.2 ⟨ss, rfl, hleg, hb⟩) hl
    · intro h; obtain ⟨ss, hl, hleg, hb⟩ := hleast.1; exact ⟨ss, by omega, hleg, hb⟩
  unfold costAtMost
  have hne : ((Finset.range (k + 1)).filter fun t' => test M n r t' = true).Nonempty :=
    ⟨t, by simp only [Finset.mem_filter, Finset.mem_range, htest]; omega⟩
  dsimp only
  rw [dif_pos hne]; congr 1
  apply le_antisymm
  · apply Finset.min'_le; simp only [Finset.mem_filter, Finset.mem_range, htest]; omega
  · apply Finset.le_min'; intro y hy
    simp only [Finset.mem_filter, Finset.mem_range, htest] at hy; exact hy.2

theorem part3 : ∀ M n r, attainable M n r → ∃ t,
      (∀ k, t ≤ k → costAtMost M n r k = some t) ∧
      IsLeast {l | ∃ ss : List (Finset (Fin M)),
        ss.length = l ∧ legal n ss ∧ balanced r (law ss)} t := by
  rintro M n r ⟨ss, hleg, hb⟩
  classical
  have hex : ∃ l, ∃ ss : List (Finset (Fin M)), ss.length = l ∧ legal n ss ∧ balanced r (law ss) :=
    ⟨ss.length, ss, rfl, hleg, hb⟩
  have hleast : IsLeast {l | ∃ ss : List (Finset (Fin M)),
      ss.length = l ∧ legal n ss ∧ balanced r (law ss)} (Nat.find hex) :=
    ⟨Nat.find_spec hex, fun l hl => Nat.find_min' hex hl⟩
  exact ⟨Nat.find hex, fun k hk => cost_eq hleast hk, hleast⟩

theorem part4 : ∀ M n r p, r ≤ M → attainable M n r → p.Prime → p ∣ M.descFactorial r →
      p ≤ n := by
  rintro M n r p hr ⟨ss, hleg, hb⟩ hp hdvd
  have h1 := hb (Fin.castLE hr) (Fin.castLE hr) (fun i j h => Fin.castLE_injective hr h)
    (fun i j h => Fin.castLE_injective hr h)
  rw [mass_law] at h1
  have hd : p ∣ prodF ss := h1 ▸ dvd_mul_of_dvd_left hdvd _
  unfold prodF at hd
  obtain ⟨x, hx, hpx⟩ := (Prime.dvd_prod_iff hp.prime).1 hd
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
  exact le_trans ((Nat.Prime.dvd_factorial hp).1 hpx) (hleg s hs)

theorem part5 : ∀ M n p, p.Prime → n < p → p ∣ M →
      IsGreatest {r | r ≤ M ∧ attainable M n r} 0 := by
  intro M n p hp hnp hpM
  refine ⟨⟨Nat.zero_le _, attain0⟩, ?_⟩
  rintro r ⟨hr, ha⟩
  by_contra h0
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have : p ∣ (M' + 1).descFactorial (r' + 1) := by
    rw [Nat.succ_descFactorial_succ]; exact dvd_mul_of_dvd_left hpM _
  have := part4 _ _ _ _ hr ha hp this
  omega

theorem part6 : ∀ M (a : Fin M) (q : Histogram M) (v : ℕ),
      (∀ x : Fin M, (∑ f : Deck M, if f x = a then q f else 0) = v) →
        balanced M (advance (Finset.univ.erase a) q) := by
  intro M a q v hv a' b' ha' hb'
  have ha2 : Function.Bijective a' := Finite.injective_iff_bijective.1 (fun i j h => ha' i j h)
  have hb2 : Function.Bijective b' := Finite.injective_iff_bijective.1 (fun i j h => hb' i j h)
  set A := Equiv.ofBijective a' ha2
  set B := Equiv.ofBijective b' hb2
  set g0 : Deck M := A.symm.trans B with hg0
  have hg0a : ∀ i, g0 (a' i) = b' i := by
    intro i
    simp only [hg0, Equiv.trans_apply]
    have : A.symm (a' i) = i := by
      rw [Equiv.symm_apply_eq]; rfl
    rw [this]; rfl
  have hfib : fiber (advance (univ.erase a) q) a' b' = advance (univ.erase a) q g0 := by
    unfold fiber
    rw [Finset.sum_eq_single g0]
    · rw [if_pos hg0a]
    · intro g _ hg
      rw [if_neg]
      intro h; apply hg
      apply Equiv.ext; intro x
      have hx : x = a' (A.symm x) := by
        have := A.apply_symm_apply x
        exact this.symm
      rw [hx, h, hg0a]
    · simp
  have hval : advance (univ.erase a) q g0 = v := by
    unfold advance
    rw [← hv (g0⁻¹ a), ← Finset.sum_filter]
    apply Finset.sum_nbij' (fun h => h⁻¹ * g0) (fun f => g0 * f⁻¹)
    · intro h hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hfix : h a = a := by
        by_contra hc
        have := mem_P.1 hh a hc
        simp at this
      have e1 : g0 (g0⁻¹ a) = a := by simp
      rw [Equiv.Perm.mul_apply, e1, Equiv.Perm.inv_eq_iff_eq]
      exact hfix.symm
    · intro f hf
      have hf2 : f (g0⁻¹ a) = a := by simpa using hf
      rw [mem_P]
      intro x hx
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      rintro rfl
      apply hx
      have : f⁻¹ x = g0⁻¹ x := by
        rw [Equiv.Perm.inv_eq_iff_eq]; exact hf2.symm
      rw [Equiv.Perm.mul_apply, this]; simp
    · intro h _; group
    · intro f _; group
    · intro h _; rfl
  have hmass : mass (advance (univ.erase a) q) = (M - 1).factorial * (M * v) := by
    rw [mass_advance, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
      Fintype.card_fin]
    congr 1
    unfold mass
    have : ∀ f : Deck M, q f = ∑ x : Fin M, if f x = a then q f else 0 := by
      intro f
      have e : ∀ x, (f x = a ↔ x = f.symm a) := by
        intro x; constructor
        · rintro rfl; simp
        · rintro rfl; simp
      simp_rw [e]
      rw [Finset.sum_ite_eq']; simp
    rw [Finset.sum_congr rfl (fun f _ => this f), Finset.sum_comm]
    simp [hv]
  rw [Nat.descFactorial_self, hfib, hval, hmass]
  have hM : 0 < M := Fin.pos a
  rw [← Nat.mul_factorial_pred hM.ne']; ring

lemma unif_exists (n : ℕ) : ∀ M, 0 < M → (∀ p, p.Prime → p ∣ M → p ≤ n) →
    ∃ L : List (Finset (Fin M)), legal n L ∧ ∀ x y, M * L.foldr T (delta x) y = prodF L := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
  intro hM h
  by_cases h1 : M = 1
  · subst h1
    refine ⟨[], fun s hs => by simp at hs, ?_⟩
    intro x y
    simp [delta, prodF, Subsingleton.elim x y]
  · have hp : M.minFac.Prime := Nat.minFac_prime h1
    obtain ⟨m, hm⟩ := Nat.minFac_dvd M
    have hp2 := hp.two_le
    have hmpos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · rw [h0, mul_zero] at hm; omega
      · exact h0
    have hmlt : m < M := by
      rw [hm]; nlinarith
    obtain ⟨L, hleg, hU⟩ := ih m hmlt hmpos (fun q hq hqm => h q hq (by
      rw [hm]; exact dvd_mul_of_dvd_right hqm _))
    have hpn : M.minFac ≤ n := h _ hp (Nat.minFac_dvd M)
    have key : ∃ L' : List (Finset (Fin (M.minFac * m))), legal n L' ∧
        ∀ x y, (M.minFac * m) * L'.foldr T (delta x) y = prodF L' :=
      ⟨stepL M.minFac m L, step_legal _ _ _ L hpn hleg, step_unif _ _ L hU⟩
    rw [← hm] at key
    exact key

lemma attain_of_unif {M : ℕ} (L : List (Finset (Fin M)))
    (hU : ∀ x y, M * L.foldr T (delta x) y = prodF L) : balanced 1 (law L) := by
  rw [balanced1_iff]
  intro x y
  rw [pos_law, mass_law]; exact hU x y

theorem part7 : ∀ M n, 0 < M → (attainable M n 1 ↔ ∀ p, p.Prime → p ∣ M → p ≤ n) := by
  intro M n hM
  constructor
  · intro h p hp hpM
    exact part4 M n 1 p hM h hp (by rw [Nat.descFactorial_one]; exact hpM)
  · intro h
    obtain ⟨L, hleg, hU⟩ := unif_exists n M hM h
    exact ⟨L, hleg, attain_of_unif L hU⟩

theorem part8 : ∀ a b n, 0 < a → 0 < b → a ≤ n → b ≤ n → test (a * b) n 1 (a + b) = true := by
  intro a b n ha hb han hbn
  rw [testIff]
  let L : List (Finset (Fin b)) := [Finset.univ]
  have hU : ∀ x y, b * L.foldr T (delta x) y = prodF L := by
    intro x y
    simp only [L, List.foldr_cons, List.foldr_nil, prodF, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    rw [T.eq_1, if_pos (Finset.mem_univ y), Finset.card_univ, Fintype.card_fin]
    have : ∑ z, delta x z = 1 := by simp [delta]
    rw [this, mul_one, Nat.mul_factorial_pred hb.ne']
  have hlegL : legal n L := by
    intro s hs
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hs
    rw [hs, Finset.card_univ, Fintype.card_fin]; exact hbn
  refine ⟨stepL a b L, ?_, step_legal a b n L han hlegL, attain_of_unif _
    (step_unif a b L hU)⟩
  rw [step_length]; simp [L]; omega

end M36

namespace M36
open OMA.S_mo_36071 Finset

def ss0 : List (Finset (Fin 4)) := [{0, 1}, {2, 3}, {0, 2}, {0, 1, 3}]

theorem ss0_val : ∀ g ∈ permsOfFinset (Finset.univ : Finset (Fin 4)), law ss0 g = 2 := by
  decide +kernel

theorem low_check : ∀ s1 s2 s3 : Finset (Fin 4), s1.card ≤ 3 → s2.card ≤ 3 → s3.card ≤ 3 →
    ∃ x y : Fin 4, 4 * T s1 (T s2 (T s3 (delta x))) y ≠ prodF [s1, s2, s3] := by
  decide +kernel

end M36

namespace M36
open OMA.S_mo_36071 Finset

lemma fiber_full {M : ℕ} (q : Histogram M) (a b : Fin M → Fin M)
    (ha : ∀ i j, a i = a j → i = j) (hb : ∀ i j, b i = b j → i = j) :
    ∃ g0 : Deck M, fiber q a b = q g0 := by
  have ha2 : Function.Bijective a := Finite.injective_iff_bijective.1 (fun i j h => ha i j h)
  have hb2 : Function.Bijective b := Finite.injective_iff_bijective.1 (fun i j h => hb i j h)
  set A := Equiv.ofBijective a ha2
  set B := Equiv.ofBijective b hb2
  set g0 : Deck M := A.symm.trans B with hg0
  have hg0a : ∀ i, g0 (a i) = b i := by
    intro i
    simp only [hg0, Equiv.trans_apply]
    have : A.symm (a i) = i := by
      rw [Equiv.symm_apply_eq]; rfl
    rw [this]; rfl
  refine ⟨g0, ?_⟩
  unfold fiber
  rw [Finset.sum_eq_single g0]
  · rw [if_pos hg0a]
  · intro g _ hg
    rw [if_neg]
    intro h; apply hg
    apply Equiv.ext; intro x
    have hx : x = a (A.symm x) := (A.apply_symm_apply x).symm
    rw [hx, h, hg0a]
  · simp

lemma fiber_id {M : ℕ} (q : Histogram M) (g : Deck M) :
    fiber q (fun i => i) (fun i => g i) = q g := by
  unfold fiber
  rw [Finset.sum_eq_single g]
  · rw [if_pos (fun i => rfl)]
  · intro g' _ hg'; rw [if_neg]; intro h; exact hg' (Equiv.ext h)
  · simp

lemma bal_imp_const {M : ℕ} {q : Histogram M} (h : balanced M q) (g : Deck M) :
    M.factorial * q g = mass q := by
  have := h (fun i => i) (fun i => g i) (fun i j h => h) (fun i j h => g.injective h)
  rwa [fiber_id, Nat.descFactorial_self] at this

lemma const_imp_bal {M : ℕ} {q : Histogram M} (h : ∀ g, M.factorial * q g = mass q) :
    balanced M q := by
  intro a b ha hb
  obtain ⟨g0, hg0⟩ := fiber_full q a b ha hb
  rw [Nat.descFactorial_self, hg0]; exact h g0

lemma univ_perm {M : ℕ} : (Finset.univ : Finset (Deck M)) = permsOfFinset Finset.univ := by
  ext g; simp [mem_P]

lemma card_fix {M : ℕ} (x y : Fin M) :
    (Finset.univ.filter fun g : Deck M => g x = y).card = (M - 1).factorial := by
  have := cnt_in (s := (Finset.univ : Finset (Fin M))) (Finset.mem_univ x) (Finset.mem_univ y)
  rw [Finset.card_univ, Fintype.card_fin] at this
  rw [← this, cnt, univ_perm]

lemma bal4_pos (q : Histogram 4) (h : balanced 4 q) (x y : Fin 4) : 4 * pos q x y = mass q := by
  have h24 : 24 * pos q x y = mass q * 6 := by
    unfold pos; rw [Finset.mul_sum]
    have : ∀ g : Deck 4, 24 * (if g x = y then q g else 0) = if g x = y then mass q else 0 := by
      intro g; split_ifs
      · have hf : (4 : ℕ).factorial = 24 := by decide
        have := bal_imp_const h g
        rw [hf] at this; exact this
      · rfl
    have h6 : (4 - 1 : ℕ).factorial = 6 := by decide
    rw [Finset.sum_congr rfl (fun g _ => this g), ← Finset.sum_filter, Finset.sum_const,
      card_fix, smul_eq_mul, h6, mul_comm]
  omega

theorem part9 : costAtMost 4 3 4 4 = some 4 := by
  apply cost_eq _ le_rfl
  constructor
  · refine ⟨ss0, rfl, ?_, ?_⟩
    · unfold legal; decide
    · apply const_imp_bal; intro g
      rw [mass_law, ss0_val g (by rw [← univ_perm]; exact Finset.mem_univ g)]
      decide
  · rintro l ⟨ss, rfl, hleg, hb⟩
    by_contra hlt
    have hb' : balanced 4 (law (List.replicate (3 - ss.length) ∅ ++ ss)) := by
      rw [law_pad]; exact hb
    have hleg' := legal_pad (3 - ss.length) ss hleg
    have hlen : (List.replicate (3 - ss.length) ∅ ++ ss).length = 3 := by simp; omega
    obtain ⟨s1, s2, s3, he⟩ := List.length_eq_three.1 hlen
    rw [he] at hb' hleg'
    obtain ⟨x, y, hne⟩ := low_check s1 s2 s3 (hleg' s1 (by simp)) (hleg' s2 (by simp))
      (hleg' s3 (by simp))
    apply hne
    have := bal4_pos _ hb' x y
    rw [pos_law, mass_law] at this
    exact this

end M36


theorem OMA.solution : type_of% @OMA.S_mo_36071.main :=
  ⟨M36.part1, M36.part2, M36.part3, M36.part4, M36.part5, M36.part6, M36.part7,
    M36.part8, M36.part9⟩
