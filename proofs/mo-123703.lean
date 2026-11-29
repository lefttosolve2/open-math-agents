import OMAStatements.S_mo_123703

open OMA.S_mo_123703

namespace OMA.S_mo_123703_Proof

private def natListProd : List ℕ → ℕ
  | [] => 1
  | a :: t => Nat.mul a (natListProd t)

private lemma list_prod_eq : ∀ l : List ℕ, l.prod = natListProd l
  | [] => rfl
  | a :: t => by simp [natListProd, list_prod_eq t]

private def fastColLen : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: t, j => if Nat.blt j a then Nat.add 1 (fastColLen t j) else fastColLen t j

private lemma colLen_eq : ∀ (l : List ℕ) (j : ℕ), colLen l j = fastColLen l j
  | [], _ => rfl
  | a :: t, j => by
    have ih := colLen_eq t j
    unfold colLen at ih ⊢
    unfold fastColLen
    by_cases h : j < a
    · have hb : Nat.blt j a = true := Nat.blt_eq.mpr h
      simp [h, hb, ih, Nat.add_comm]
    · have hb : Nat.blt j a = false := Bool.eq_false_iff.mpr (fun ht => h (Nat.blt_eq.mp ht))
      simp [h, hb, ih]

private def fastHookProd (l : List ℕ) : ℕ :=
  natListProd ((List.range l.length).map (fun i =>
    let ri := l.getD i 0
    natListProd ((List.range ri).map (fun j =>
      Nat.sub (Nat.sub (Nat.add (Nat.sub ri j) (fastColLen l j)) i) 1))))

private lemma hookProd_eq (l : List ℕ) : hookProd l = fastHookProd l := by
  unfold hookProd fastHookProd
  rw [list_prod_eq]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [list_prod_eq]
  congr 1
  apply List.map_congr_left
  intro j _
  rw [colLen_eq]
  rfl

private def fastDimFor (factN : ℕ) (l : List ℕ) : ℕ :=
  Nat.div factN (fastHookProd l)

private lemma dim_eq_fastDimFor {n factN : ℕ} {l : List ℕ}
    (hsum : l.sum = n) (hfact : n.factorial = factN) :
    dim l = fastDimFor factN l := by
  unfold dim fastDimFor
  rw [hsum, hfact, hookProd_eq]
  rfl

private def natListEq : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: t1, b :: t2 => Nat.beq a b && natListEq t1 t2
  | _, _ => false

private lemma natListEq_iff : ∀ (l1 l2 : List ℕ), natListEq l1 l2 = true ↔ l1 = l2
  | [], [] => by simp [natListEq]
  | [], _ :: _ => by simp [natListEq]
  | _ :: _, [] => by simp [natListEq]
  | a :: t1, b :: t2 => by
    simp [natListEq, Bool.and_eq_true, Nat.beq_eq, natListEq_iff t1 t2]

private def partsAux : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, 0, _ => [[]]
  | 0, _ + 1, _ => []
  | _ + 1, 0, _ => [[]]
  | fuel + 1, n + 1, maxP =>
    let lim := if Nat.ble maxP (n + 1) then maxP else n + 1
    ((List.range lim).map (fun i =>
      let p := Nat.add i 1
      (partsAux fuel (Nat.sub (n + 1) p) p).map (fun rest => p :: rest))).flatten

private lemma length_le_sum : ∀ l : List ℕ, (∀ x ∈ l, 0 < x) → l.length ≤ l.sum
  | [], _ => by simp
  | a :: rest, h => by
    have ha : 0 < a := h a List.mem_cons_self
    have hrest := length_le_sum rest (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [List.length_cons, List.sum_cons]
    omega

private lemma mem_le_sum : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.sum
  | [], _, hx => by simp at hx
  | a :: rest, x, hx => by
    simp only [List.mem_cons, List.sum_cons] at hx ⊢
    rcases hx with rfl | hx
    · omega
    · have := mem_le_sum rest x hx
      omega

private lemma mem_partsAux :
    ∀ (l : List ℕ) (fuel n maxP : ℕ),
      l.length ≤ fuel →
      (∀ x ∈ l, 0 < x) →
      (∀ x ∈ l, x ≤ maxP) →
      l.Pairwise (· ≥ ·) →
      l.sum = n →
      l ∈ partsAux fuel n maxP
  | [], fuel, n, maxP, _, _, _, _, hsum => by
    simp only [List.sum_nil] at hsum
    subst hsum
    cases fuel <;> simp [partsAux]
  | p :: rest, fuel, n, maxP, hlen, hpos, hmax, hpw, hsum => by
    have hp_pos : 0 < p := hpos p List.mem_cons_self
    have hp_max : p ≤ maxP := hmax p List.mem_cons_self
    have hsum_cons : p + rest.sum = n := by simpa [List.sum_cons] using hsum
    cases fuel with
    | zero =>
      simp at hlen
    | succ fuel' =>
      cases n with
      | zero => omega
      | succ n' =>
        simp only [List.pairwise_cons] at hpw
        have hrest_mem : rest ∈ partsAux fuel' (Nat.sub (n' + 1) p) p := by
          refine mem_partsAux rest fuel' (Nat.sub (n' + 1) p) p ?_ ?_ ?_ hpw.2 ?_
          · simp only [List.length_cons] at hlen; omega
          · exact fun x hx => hpos x (List.mem_cons_of_mem p hx)
          · exact fun x hx => hpw.1 x hx
          · change rest.sum = n' + 1 - p; omega
        have hlim : p - 1 < (if Nat.ble maxP (n' + 1) then maxP else n' + 1) := by
          by_cases hle : maxP ≤ n' + 1
          · have hb : Nat.ble maxP (n' + 1) = true := Nat.ble_eq.mpr hle
            simp only [hb, ite_true]
            omega
          · have hb : Nat.ble maxP (n' + 1) = false :=
              Bool.eq_false_iff.mpr (fun ht => hle (Nat.ble_eq.mp ht))
            simp only [hb, Bool.false_eq_true, ite_false]
            omega
        simp only [partsAux, List.mem_flatten, List.mem_map, List.mem_range]
        refine ⟨(partsAux fuel' (Nat.sub (n' + 1) p) p).map (fun r => p :: r), ?_, ?_⟩
        · refine ⟨p - 1, hlim, ?_⟩
          have hp_eq : Nat.add (p - 1) 1 = p := by change (p - 1) + 1 = p; omega
          simp only [hp_eq]
        · exact List.mem_map.mpr ⟨rest, hrest_mem, rfl⟩

private lemma isPart_mem_partsAux {n : ℕ} {l : List ℕ} (hl : IsPart n l) :
    l ∈ partsAux n n n := by
  rcases hl with ⟨hpos, hpw, hsum⟩
  refine mem_partsAux l n n n ?_ hpos ?_ hpw hsum
  · rw [← hsum]
    exact length_le_sum l hpos
  · intro x hx
    rw [← hsum]
    exact mem_le_sum l x hx

private def fastCheckPart (factN c1 c2 : ℕ) (e1 e2 e3 e4 : List ℕ) (l : List ℕ) : Bool :=
  let d := fastDimFor factN l
  (Nat.beq d c1 == (natListEq l e1 || natListEq l e2)) &&
  (Nat.beq d c2 == (natListEq l e3 || natListEq l e4))

private lemma fastCheckPart_sound {n factN c1 c2 : ℕ} {e1 e2 e3 e4 l : List ℕ}
    (hsum : l.sum = n) (hfact : n.factorial = factN)
    (hc1 : (n - 1).choose 2 - 1 = c1) (hc2 : (n - 1).choose 2 = c2)
    (he1 : [n - 2, 2] = e1) (he2 : [2, 2] ++ List.replicate (n - 4) 1 = e2)
    (he3 : [n - 2, 1, 1] = e3) (he4 : [3] ++ List.replicate (n - 3) 1 = e4)
    (h : fastCheckPart factN c1 c2 e1 e2 e3 e4 l = true) :
    (dim l = (n - 1).choose 2 - 1 ↔
      (l = [n - 2, 2] ∨ l = [2, 2] ++ List.replicate (n - 4) 1)) ∧
    (dim l = (n - 1).choose 2 ↔
      (l = [n - 2, 1, 1] ∨ l = [3] ++ List.replicate (n - 3) 1)) := by
  rw [dim_eq_fastDimFor hsum hfact, hc1, hc2, he1, he2, he3, he4]
  simp only [fastCheckPart, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨h1, h2⟩
  constructor
  · rw [← Nat.beq_eq, h1, Bool.or_eq_true, natListEq_iff, natListEq_iff]
  · rw [← Nat.beq_eq, h2, Bool.or_eq_true, natListEq_iff, natListEq_iff]

private lemma check_9 :
    (partsAux 9 9 9).all
      (fastCheckPart 362880 27 28
        [7, 2] [2, 2, 1, 1, 1, 1, 1]
        [7, 1, 1] [3, 1, 1, 1, 1, 1, 1]) = true := by
  decide

private lemma check_10 :
    (partsAux 10 10 10).all
      (fastCheckPart 3628800 35 36
        [8, 2] [2, 2, 1, 1, 1, 1, 1, 1]
        [8, 1, 1] [3, 1, 1, 1, 1, 1, 1, 1]) = true := by
  decide

private lemma check_11 :
    (partsAux 11 11 11).all
      (fastCheckPart 39916800 44 45
        [9, 2] [2, 2, 1, 1, 1, 1, 1, 1, 1]
        [9, 1, 1] [3, 1, 1, 1, 1, 1, 1, 1, 1]) = true := by
  decide

private lemma check_12 :
    (partsAux 12 12 12).all
      (fastCheckPart 479001600 54 55
        [10, 2] [2, 2, 1, 1, 1, 1, 1, 1, 1, 1]
        [10, 1, 1] [3, 1, 1, 1, 1, 1, 1, 1, 1, 1]) = true := by
  decide

end OMA.S_mo_123703_Proof

theorem OMA.solution : type_of% @OMA.S_mo_123703.main := by
  intro n hn l hl
  have hmem := OMA.S_mo_123703_Proof.isPart_mem_partsAux hl
  have hsum : l.sum = n := hl.2.2
  simp only [Finset.mem_Icc] at hn
  have hn_cases : n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 := by omega
  rcases hn_cases with rfl | rfl | rfl | rfl
  · exact OMA.S_mo_123703_Proof.fastCheckPart_sound hsum (by decide) (by decide) (by decide)
      rfl rfl rfl rfl (List.all_eq_true.mp OMA.S_mo_123703_Proof.check_9 l hmem)
  · exact OMA.S_mo_123703_Proof.fastCheckPart_sound hsum (by decide) (by decide) (by decide)
      rfl rfl rfl rfl (List.all_eq_true.mp OMA.S_mo_123703_Proof.check_10 l hmem)
  · exact OMA.S_mo_123703_Proof.fastCheckPart_sound hsum (by decide) (by decide) (by decide)
      rfl rfl rfl rfl (List.all_eq_true.mp OMA.S_mo_123703_Proof.check_11 l hmem)
  · exact OMA.S_mo_123703_Proof.fastCheckPart_sound hsum (by decide) (by decide) (by decide)
      rfl rfl rfl rfl (List.all_eq_true.mp OMA.S_mo_123703_Proof.check_12 l hmem)
