import OMAReductions.R_oeis_a391791_R1

open OMA.S_oeis_a391791

private lemma U_symm : ∀ (k : ℕ) (S : Finset ℕ) (x y : ℕ), U k S x y = U k S y x
  | 0, _, x, y => max_comm x y
  | k + 1, S, x, y => by
      simp only [U]
      have h1 : S.sup (fun c => U k (S.erase c) (x + c) y) =
          S.sup (fun c => U k (S.erase c) y (x + c)) := by
        refine Finset.sup_congr rfl fun c _ => U_symm k (S.erase c) (x + c) y
      have h2 : S.sup (fun c => U k (S.erase c) x (y + c)) =
          S.sup (fun c => U k (S.erase c) (y + c) x) := by
        refine Finset.sup_congr rfl fun c _ => U_symm k (S.erase c) x (y + c)
      rw [h1, h2, add_comm]

private lemma sup_add_left {α : Type*} (S : Finset α) (hS : S.Nonempty) (A : ℕ)
    (f : α → ℕ) : S.sup (fun c => A + f c) = A + S.sup f := by
  apply le_antisymm
  · refine Finset.sup_le fun c hc => Nat.add_le_add_left (Finset.le_sup hc) A
  · obtain ⟨c, hc, hmax⟩ := Finset.exists_mem_eq_sup S hS f
    rw [hmax]
    exact Finset.le_sup (f := fun c => A + f c) hc

private lemma U_add : ∀ (k : ℕ) (S : Finset ℕ), S.card = k →
    ∀ x y a : ℕ, U k S (x + a) (y + a) = 2 ^ k * a + U k S x y
  | 0, S, _, x, y, a => by
      simp only [U, pow_zero, one_mul]
      omega
  | k + 1, S, hk, x, y, a => by
      have hS : S.Nonempty := Finset.card_pos.mp (by omega)
      simp only [U]
      have h1 : S.sup (fun c => U k (S.erase c) (x + a + c) (y + a)) =
          2 ^ k * a + S.sup (fun c => U k (S.erase c) (x + c) y) := by
        have hcon : S.sup (fun c => U k (S.erase c) (x + a + c) (y + a)) =
            S.sup (fun c => 2 ^ k * a + U k (S.erase c) (x + c) y) := by
          refine Finset.sup_congr rfl fun c hc => ?_
          have hcard : (S.erase c).card = k := by
            rw [Finset.card_erase_of_mem hc, hk]
            omega
          rw [add_right_comm x a c]
          exact U_add k (S.erase c) hcard (x + c) y a
        rw [hcon, sup_add_left S hS]
      have h2 : S.sup (fun c => U k (S.erase c) (x + a) (y + a + c)) =
          2 ^ k * a + S.sup (fun c => U k (S.erase c) x (y + c)) := by
        have hcon : S.sup (fun c => U k (S.erase c) (x + a) (y + a + c)) =
            S.sup (fun c => 2 ^ k * a + U k (S.erase c) x (y + c)) := by
          refine Finset.sup_congr rfl fun c hc => ?_
          have hcard : (S.erase c).card = k := by
            rw [Finset.card_erase_of_mem hc, hk]
            omega
          rw [add_right_comm y a c]
          exact U_add k (S.erase c) hcard x (y + c) a
        rw [hcon, sup_add_left S hS]
      rw [h1, h2]
      have hpow : 2 ^ (k + 1) * a = 2 ^ k * a + 2 ^ k * a := by
        rw [pow_succ]; ring
      rw [hpow]
      omega

private def V (k : ℕ) (S : Finset ℕ) (d : ℕ) : ℕ := U k S d 0

private lemma U_eq_V (k : ℕ) (S : Finset ℕ) (hk : S.card = k) (x y : ℕ) :
    U k S x y = 2 ^ k * min x y + V k S (if y ≤ x then x - y else y - x) := by
  by_cases hyx : y ≤ x
  · have hmin : min x y = y := min_eq_right hyx
    rw [if_pos hyx, hmin]
    have hadd := U_add k S hk (x - y) 0 y
    rw [Nat.sub_add_cancel hyx, Nat.zero_add] at hadd
    exact hadd
  · have hxy : x ≤ y := by omega
    have hmin : min x y = x := min_eq_left hxy
    rw [if_neg hyx, hmin, U_symm]
    have hadd := U_add k S hk (y - x) 0 x
    rw [Nat.sub_add_cancel hxy, Nat.zero_add] at hadd
    exact hadd

private lemma V_zero (S : Finset ℕ) (d : ℕ) : V 0 S d = d := by
  simp [V, U]

private lemma V_succ (k : ℕ) (S : Finset ℕ) (hk : S.card = k + 1) (d : ℕ) :
    V (k + 1) S d =
      S.sup (fun c => V k (S.erase c) (d + c)) +
      S.sup (fun c => 2 ^ k * min d c + V k (S.erase c) (if c ≤ d then d - c else c - d)) := by
  simp only [V, U]
  refine congrArg₂ (· + ·) rfl ?_
  refine Finset.sup_congr rfl fun c hc => ?_
  rw [Nat.zero_add]
  have hcard : (S.erase c).card = k := by rw [Finset.card_erase_of_mem hc, hk]; omega
  exact U_eq_V k (S.erase c) hcard d c

private lemma V_ge_sum : ∀ (k : ℕ) (S : Finset ℕ), S.card = k → ∀ δ : ℕ,
    V k S (S.sum id + δ) = 2 ^ k * δ + V k S (S.sum id)
  | 0, S, hk, δ => by
      have hS : S = ∅ := Finset.card_eq_zero.mp hk
      subst hS
      simp [V, U]
  | k + 1, S, hk, δ => by
      have hS : S.Nonempty := Finset.card_pos.mp (by omega)
      rw [V_succ k S hk, V_succ k S hk]
      have h1 : S.sup (fun c => V k (S.erase c) (S.sum id + δ + c)) =
          2 ^ k * δ + S.sup (fun c => V k (S.erase c) (S.sum id + c)) := by
        have hcon : S.sup (fun c => V k (S.erase c) (S.sum id + δ + c)) =
            S.sup (fun c => 2 ^ k * δ + V k (S.erase c) (S.sum id + c)) := by
          refine Finset.sup_congr rfl fun c hc => ?_
          have hcard : (S.erase c).card = k := by rw [Finset.card_erase_of_mem hc, hk]; omega
          have hsum : id c + (S.erase c).sum id = S.sum id := Finset.add_sum_erase S id hc
          change c + (S.erase c).sum id = S.sum id at hsum
          have ha : S.sum id + δ + c = (S.erase c).sum id + (2 * c + δ) := by omega
          have hb : S.sum id + c = (S.erase c).sum id + 2 * c := by omega
          rw [ha, hb, V_ge_sum k (S.erase c) hcard (2 * c + δ),
            V_ge_sum k (S.erase c) hcard (2 * c)]
          have hpow : 2 ^ k * (2 * c + δ) = 2 ^ k * δ + 2 ^ k * (2 * c) := by ring
          omega
        rw [hcon, sup_add_left S hS]
      have h2 : S.sup (fun c => 2 ^ k * min (S.sum id + δ) c +
            V k (S.erase c) (if c ≤ S.sum id + δ then S.sum id + δ - c else c - (S.sum id + δ))) =
          2 ^ k * δ + S.sup (fun c => 2 ^ k * min (S.sum id) c +
            V k (S.erase c) (if c ≤ S.sum id then S.sum id - c else c - S.sum id)) := by
        have hcon : S.sup (fun c => 2 ^ k * min (S.sum id + δ) c +
              V k (S.erase c) (if c ≤ S.sum id + δ then S.sum id + δ - c else c - (S.sum id + δ))) =
            S.sup (fun c => 2 ^ k * δ + (2 ^ k * min (S.sum id) c +
              V k (S.erase c) (if c ≤ S.sum id then S.sum id - c else c - S.sum id))) := by
          refine Finset.sup_congr rfl fun c hc => ?_
          have hcard : (S.erase c).card = k := by rw [Finset.card_erase_of_mem hc, hk]; omega
          have hsum : id c + (S.erase c).sum id = S.sum id := Finset.add_sum_erase S id hc
          change c + (S.erase c).sum id = S.sum id at hsum
          have hle : c ≤ S.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hc
          have hleδ : c ≤ S.sum id + δ := by omega
          rw [if_pos hleδ, if_pos hle, min_eq_right hleδ, min_eq_right hle]
          have ha : S.sum id + δ - c = (S.erase c).sum id + δ := by omega
          have hb : S.sum id - c = (S.erase c).sum id := by omega
          rw [ha, hb, V_ge_sum k (S.erase c) hcard δ]
          omega
        rw [hcon, sup_add_left S hS]
      rw [h1, h2]
      have hpow : 2 ^ (k + 1) * δ = 2 ^ k * δ + 2 ^ k * δ := by rw [pow_succ]; ring
      omega

private inductive BTree (α : Type) where
  | leaf : α → BTree α
  | node : BTree α → BTree α → BTree α

private def bget : BTree (List ℕ) → ℕ → List ℕ
  | BTree.leaf v, _ => v
  | BTree.node l r, m => if m % 2 = 0 then bget l (m / 2) else bget r (m / 2)

private def zipMaxTail (step cur : ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: as, b :: bs => max a b :: zipMaxTail step cur as bs
  | a :: as, [] => max a (cur + step) :: zipMaxTail step (cur + step) as []

private lemma zipMaxTail_length (step cur : ℕ) (as bs : List ℕ) :
    (zipMaxTail step cur as bs).length = as.length := by
  induction as generalizing cur bs with
  | nil => rfl
  | cons a as ih => cases bs <;> simp [zipMaxTail, ih]

private lemma zipMaxTail_getElem (step cur : ℕ) (as bs : List ℕ) (d : ℕ)
    (hd : d < as.length) :
    (zipMaxTail step cur as bs)[d]'(by rw [zipMaxTail_length]; exact hd) =
      if hdb : d < bs.length then max as[d] (bs[d]'hdb)
      else max as[d] (cur + (d + 1 - bs.length) * step) := by
  induction as generalizing cur bs d with
  | nil => simp at hd
  | cons a as ih =>
      cases bs with
      | nil =>
          cases d with
          | zero => simp [zipMaxTail]
          | succ d =>
              simp only [zipMaxTail, List.getElem_cons_succ, List.length_nil, Nat.not_lt_zero,
                ↓reduceDIte, Nat.sub_zero]
              rw [ih (cur + step) [] d (by simpa using hd)]
              simp only [List.length_nil, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero]
              congr 1; ring
      | cons b bs =>
          cases d with
          | zero => simp [zipMaxTail]
          | succ d =>
              simp only [zipMaxTail, List.getElem_cons_succ, List.length_cons]
              rw [ih cur bs d (by simpa using hd)]
              by_cases hdb : d < bs.length
              · have hdb' : d + 1 < bs.length + 1 := by omega
                simp [hdb, hdb']
              · have hdb' : ¬ d + 1 < bs.length + 1 := by omega
                simp only [hdb, ↓reduceDIte, hdb']
                congr 3; omega

private def takeRevExt (step : ℕ) : ℕ → ℕ → List ℕ → List ℕ → List ℕ
  | 0, _, _, acc => acc
  | rem + 1, lastV, x :: xs, acc => takeRevExt step rem lastV xs (x :: acc)
  | rem + 1, lastV, [], acc => takeRevExt step rem (lastV + step) [] ((lastV + step) :: acc)

private lemma takeRevExt_length (step rem lastV : ℕ) (xs acc : List ℕ) :
    (takeRevExt step rem lastV xs acc).length = rem + acc.length := by
  induction rem generalizing lastV xs acc with
  | zero => simp [takeRevExt]
  | succ rem ih =>
      cases xs with
      | nil => simp [takeRevExt, ih]; omega
      | cons x xs => simp [takeRevExt, ih]; omega

private lemma takeRevExt_getElem (step rem lastV : ℕ) (xs acc : List ℕ) (i : ℕ)
    (hi : i < rem + acc.length) :
    (takeRevExt step rem lastV xs acc)[i]'(by rw [takeRevExt_length]; exact hi) =
      if hi_rem : i < rem then
        if hidx : rem - 1 - i < xs.length then xs[rem - 1 - i]
        else lastV + (rem - i - xs.length) * step
      else acc[i - rem]'(by omega) := by
  induction rem generalizing lastV xs acc i with
  | zero => simp [takeRevExt]
  | succ rem ih =>
      cases xs with
      | nil =>
          simp only [takeRevExt]
          rw [ih (lastV + step) [] ((lastV + step) :: acc) i (by simp only [List.length_cons]; omega)]
          by_cases h1 : i < rem
          · have h2 : i < rem + 1 := by omega
            simp only [h1, h2, ↓reduceDIte, List.length_nil, Nat.not_lt_zero, Nat.sub_zero]
            rw [show rem + 1 - i = (rem - i) + 1 by omega]; ring
          · by_cases h2 : i < rem + 1
            · have hi_eq : i = rem := by omega
              subst hi_eq
              simp only [lt_irrefl, ↓reduceDIte, Nat.sub_self, List.getElem_cons_zero,
                Nat.lt_add_one, List.length_nil, Nat.not_lt_zero, Nat.sub_zero]
              rw [show i + 1 - i = 1 by omega]; ring
            · have hgt : 1 ≤ i - rem := by omega
              simp only [h1, h2, ↓reduceDIte]
              have hsub : i - rem = (i - (rem + 1)) + 1 := by omega
              simp_rw [hsub]
              rfl
      | cons x xs =>
          simp only [takeRevExt]
          rw [ih lastV xs (x :: acc) i (by simp only [List.length_cons]; omega)]
          by_cases h1 : i < rem
          · have h2 : i < rem + 1 := by omega
            simp only [h1, h2, ↓reduceDIte, List.length_cons]
            have hidx_eq : rem + 1 - 1 - i = (rem - 1 - i) + 1 := by omega
            simp_rw [hidx_eq]
            by_cases hlen : rem - 1 - i < xs.length
            · have hlen' : (rem - 1 - i) + 1 < xs.length + 1 := by omega
              simp [hlen, hlen']
            · have hlen' : ¬ (rem - 1 - i) + 1 < xs.length + 1 := by omega
              simp only [hlen, hlen', ↓reduceDIte]
              congr 2; omega
          · by_cases h2 : i < rem + 1
            · have hi_eq : i = rem := by omega
              subst hi_eq
              simp
            · simp only [h1, h2, ↓reduceDIte]
              have hsub : i - rem = (i - (rem + 1)) + 1 := by omega
              simp_rw [hsub]
              rfl

private def zipMaxB2 (step bias : ℕ) : List ℕ → List ℕ → List ℕ → List ℕ
  | [], _, _ => []
  | a :: as, p :: ps, L => max a (bias + p) :: zipMaxB2 step (bias + step) as ps L
  | a :: as, [], b :: bs => max a (bias + b) :: zipMaxB2 step bias as [] bs
  | a :: as, [], [] => a :: as

private lemma zipMaxB2_length (step bias : ℕ) (as ps L : List ℕ) :
    (zipMaxB2 step bias as ps L).length = as.length := by
  induction as generalizing bias ps L with
  | nil => rfl
  | cons a as ih =>
      cases ps with
      | nil => cases L <;> simp [zipMaxB2, ih]
      | cons p ps => simp [zipMaxB2, ih]

private lemma zipMaxB2_getElem (step bias : ℕ) (as ps L : List ℕ) (d : ℕ)
    (hd : d < as.length) (hbound : ps.length ≤ d → d - ps.length < L.length) :
    (zipMaxB2 step bias as ps L)[d]'(by rw [zipMaxB2_length]; exact hd) =
      if hdp : d < ps.length then max as[d] (bias + d * step + ps[d])
      else max as[d] (bias + ps.length * step + L[d - ps.length]'(hbound (by omega))) := by
  induction as generalizing bias ps L d with
  | nil => simp at hd
  | cons a as ih =>
      cases ps with
      | nil =>
          cases L with
          | nil =>
              have := hbound (Nat.zero_le d)
              simp at this
          | cons b bs =>
              cases d with
              | zero => simp [zipMaxB2]
              | succ d =>
                  simp only [zipMaxB2, List.getElem_cons_succ, List.length_nil, Nat.not_lt_zero,
                    ↓reduceDIte, Nat.zero_mul, add_zero, Nat.sub_zero]
                  rw [ih bias [] bs d (by simpa using hd) (fun _ => by have := hbound (Nat.zero_le _); simpa using this)]
                  simp
      | cons p ps =>
          cases d with
          | zero => simp [zipMaxB2]
          | succ d =>
              simp only [List.length_cons] at hbound
              simp only [zipMaxB2, List.getElem_cons_succ, List.length_cons]
              rw [ih (bias + step) ps L d (by simpa using hd) (fun h => by
                have := hbound (by omega)
                simpa [Nat.succ_sub_succ] using this)]
              by_cases hdp : d < ps.length
              · have hdp' : d + 1 < ps.length + 1 := by omega
                simp only [hdp, hdp', ↓reduceDIte]
                congr 2; ring
              · have hdp' : ¬ d + 1 < ps.length + 1 := by omega
                simp only [hdp, hdp', ↓reduceDIte, Nat.succ_sub_succ]
                congr 2; ring

private def listAdd : List ℕ → List ℕ → List ℕ
  | x :: xs, y :: ys => (x + y) :: listAdd xs ys
  | _, _ => []

private lemma listAdd_length (a b : List ℕ) (h : a.length = b.length) :
    (listAdd a b).length = a.length := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [listAdd]
  | cons x xs ih =>
      cases b with
      | nil => simp at h
      | cons y ys =>
          simp only [listAdd, List.length_cons] at *
          congr 1
          exact ih ys (by omega)

private lemma listAdd_getElem (a b : List ℕ) (h : a.length = b.length) (i : ℕ)
    (hi : i < a.length) :
    (listAdd a b)[i]'(by rw [listAdd_length a b h]; exact hi) = a[i] + b[i]'(by omega) := by
  induction a generalizing b i with
  | nil => simp at hi
  | cons x xs ih =>
      cases b with
      | nil => simp at h
      | cons y ys =>
          cases i with
          | zero => simp [listAdd]
          | succ i =>
              simp only [listAdd, List.getElem_cons_succ]
              exact ih ys (by simpa using h) i (by simpa using hi)

private def maskToFinset (offset : ℕ) : ℕ → ℕ → Finset ℕ
  | 0, _ => ∅
  | len + 1, m =>
      let rest := maskToFinset (offset + 1) len (m / 2)
      if m % 2 = 1 then insert offset rest else rest

private def popcount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | len + 1, m => (if m % 2 = 1 then 1 else 0) + popcount len (m / 2)

private def maskSum (offset : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | len + 1, m => (if m % 2 = 1 then offset else 0) + maskSum (offset + 1) len (m / 2)

private lemma mem_maskToFinset {offset len m c : ℕ} :
    c ∈ maskToFinset offset len m ↔
      offset ≤ c ∧ c < offset + len ∧ (m / 2 ^ (c - offset)) % 2 = 1 := by
  induction len generalizing offset m with
  | zero =>
      simp only [maskToFinset, Finset.notMem_empty, add_zero, false_iff, not_and]
      intro h1 h2; omega
  | succ len ih =>
      simp only [maskToFinset]
      by_cases hodd : m % 2 = 1
      · simp only [hodd, ↓reduceIte, Finset.mem_insert, ih]
        constructor
        · rintro (rfl | ⟨h1, h2, h3⟩)
          · refine ⟨le_rfl, by omega, by simp [hodd]⟩
          · have hc : c - offset = (c - (offset + 1)) + 1 := by omega
            rw [hc, pow_succ', ← Nat.div_div_eq_div_mul]
            exact ⟨by omega, by omega, h3⟩
        · rintro ⟨h1, h2, h3⟩
          rcases eq_or_lt_of_le h1 with rfl | hlt
          · left; rfl
          · right
            have hc : c - offset = (c - (offset + 1)) + 1 := by omega
            rw [hc, pow_succ', ← Nat.div_div_eq_div_mul] at h3
            exact ⟨by omega, by omega, h3⟩
      · simp only [hodd, ↓reduceIte, ih]
        constructor
        · rintro ⟨h1, h2, h3⟩
          have hc : c - offset = (c - (offset + 1)) + 1 := by omega
          rw [hc, pow_succ', ← Nat.div_div_eq_div_mul]
          exact ⟨by omega, by omega, h3⟩
        · rintro ⟨h1, h2, h3⟩
          rcases eq_or_lt_of_le h1 with rfl | hlt
          · simp at h3; omega
          · have hc : c - offset = (c - (offset + 1)) + 1 := by omega
            rw [hc, pow_succ', ← Nat.div_div_eq_div_mul] at h3
            exact ⟨by omega, by omega, h3⟩

private lemma popcount_eq_card (offset len m : ℕ) :
    popcount len m = (maskToFinset offset len m).card := by
  induction len generalizing offset m with
  | zero => simp [popcount, maskToFinset]
  | succ len ih =>
      simp only [popcount, maskToFinset]
      by_cases hodd : m % 2 = 1
      · have hnot : offset ∉ maskToFinset (offset + 1) len (m / 2) := by
          rw [mem_maskToFinset]; omega
        rw [if_pos hodd, if_pos hodd, Finset.card_insert_of_notMem hnot, ih (offset + 1)]
        omega
      · rw [if_neg hodd, if_neg hodd, ih (offset + 1)]
        omega

private lemma maskSum_eq_sum (offset len m : ℕ) :
    maskSum offset len m = (maskToFinset offset len m).sum id := by
  induction len generalizing offset m with
  | zero => simp [maskSum, maskToFinset]
  | succ len ih =>
      simp only [maskSum, maskToFinset]
      by_cases hodd : m % 2 = 1
      · have hnot : offset ∉ maskToFinset (offset + 1) len (m / 2) := by
          rw [mem_maskToFinset]; omega
        rw [if_pos hodd, if_pos hodd, Finset.sum_insert hnot, ih (offset + 1)]
        rfl
      · rw [if_neg hodd, if_neg hodd, ih (offset + 1)]
        simp

private lemma popcount_eq_zero {len m : ℕ} (hm : m < 2 ^ len) (hp : popcount len m = 0) :
    m = 0 := by
  induction len generalizing m with
  | zero => simpa using hm
  | succ len ih =>
      simp only [popcount] at hp
      have h0 : ¬ m % 2 = 1 := by
        intro h; rw [if_pos h] at hp; omega
      rw [if_neg h0, zero_add] at hp
      have hm2 : m / 2 < 2 ^ len := by rw [pow_succ'] at hm; omega
      have hdiv := ih hm2 hp
      omega

private lemma erase_maskToFinset {offset len m i : ℕ} (hi : i < len)
    (hbit : (m / 2 ^ i) % 2 = 1) :
    2 ^ i ≤ m ∧
      maskToFinset offset len (m - 2 ^ i) = (maskToFinset offset len m).erase (offset + i) := by
  induction i generalizing offset len m with
  | zero =>
      cases len with
      | zero => omega
      | succ len =>
          simp only [pow_zero, Nat.div_one] at hbit ⊢
          have h1 : 1 ≤ m := by omega
          have hm1 : (m - 1) % 2 = 0 := by omega
          have hm2 : (m - 1) / 2 = m / 2 := by omega
          have hnot : offset ∉ maskToFinset (offset + 1) len (m / 2) := by
            rw [mem_maskToFinset]; omega
          refine ⟨h1, ?_⟩
          simp only [maskToFinset, hm1, hm2, hbit, if_neg (by decide : (0 : ℕ) ≠ 1),
            ↓reduceIte, Nat.add_zero]
          rw [Finset.erase_insert hnot]
  | succ i ih =>
      cases len with
      | zero => omega
      | succ len =>
          have hbit' : ((m / 2) / 2 ^ i) % 2 = 1 := by
            rw [Nat.div_div_eq_div_mul, ← pow_succ']
            exact hbit
          obtain ⟨hle, heq⟩ := ih (offset := offset + 1) (len := len) (m := m / 2) (by omega) hbit'
          have hle' : 2 ^ (i + 1) ≤ m := by rw [pow_succ']; omega
          have hsub_mod : (m - 2 ^ (i + 1)) % 2 = m % 2 := by
            rw [pow_succ']; omega
          have hsub_div : (m - 2 ^ (i + 1)) / 2 = m / 2 - 2 ^ i := by
            rw [pow_succ']; omega
          have hne : offset + (i + 1) ≠ offset := by omega
          refine ⟨hle', ?_⟩
          simp only [maskToFinset, hsub_mod, hsub_div]
          rw [heq, show offset + (i + 1) = (offset + 1) + i by omega]
          by_cases hodd : m % 2 = 1
          · simp only [hodd, ↓reduceIte]
            exact (Finset.erase_insert_of_ne (by omega : offset ≠ offset + 1 + i)).symm
          · simp only [hodd, ↓reduceIte]

private lemma full_maskToFinset (n : ℕ) : maskToFinset 1 n (2 ^ n - 1) = Finset.Icc 1 n := by
  ext c
  rw [mem_maskToFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2, _⟩; exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, by omega, ?_⟩
    have hc : c - 1 < n := by omega
    have hpow : 2 ^ n = 2 ^ (c - 1) * 2 ^ (n - (c - 1)) := by
      rw [← pow_add]; congr 1; omega
    have hge : 1 ≤ 2 ^ (n - (c - 1)) := Nat.one_le_pow _ _ (by omega)
    have hev : 2 ∣ 2 ^ (n - (c - 1)) := by
      obtain ⟨r, hr⟩ : ∃ r, n - (c - 1) = r + 1 := ⟨n - (c - 1) - 1, by omega⟩
      rw [hr, pow_succ]; exact dvd_mul_left 2 _
    have hdiv : (2 ^ n - 1) / 2 ^ (c - 1) = 2 ^ (n - (c - 1)) - 1 := by
      rw [hpow]
      have hlt : 2 ^ n - 1 < 2 ^ (c - 1) * 2 ^ (n - (c - 1)) := by
        rw [← hpow]; have := Nat.one_le_pow n 2 (by omega); omega
      apply Nat.div_eq_of_lt_le
      · rw [Nat.mul_sub_right_distrib, Nat.one_mul, Nat.mul_comm _ (2 ^ (c - 1)), ← hpow]
        have hpos : 1 ≤ 2 ^ (c - 1) := Nat.one_le_pow _ _ (by omega)
        omega
      · rw [show 2 ^ (n - (c - 1)) - 1 + 1 = 2 ^ (n - (c - 1)) by omega,
          Nat.mul_comm _ (2 ^ (c - 1)), ← hpow]
        exact Nat.sub_lt (Nat.one_le_pow _ _ (by omega)) (by omega)
    rw [hdiv]
    obtain ⟨k, hk⟩ := hev
    omega

private lemma erase_full_maskToFinset {n i : ℕ} (hi : i < n) :
    2 ^ i ≤ 2 ^ n - 1 ∧
      maskToFinset 1 n ((2 ^ n - 1) - 2 ^ i) = (Finset.Icc 1 n).erase (i + 1) := by
  have hmem : i + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← full_maskToFinset n, mem_maskToFinset] at hmem
  simp only [Nat.add_sub_cancel] at hmem
  have hres := erase_maskToFinset (offset := 1) hi hmem.2.2
  rw [full_maskToFinset, add_comm 1 i] at hres
  exact hres

private def stepMask (twoK c : ℕ) (L acc1 acc2 : List ℕ) : List ℕ × List ℕ :=
  let lastV := L.getLastD 0
  let startCur := lastV + twoK * (c - L.length)
  let acc1' := zipMaxTail twoK startCur acc1 (L.drop c)
  let pref := takeRevExt twoK c lastV (L.drop 1) []
  let acc2' := zipMaxB2 twoK 0 acc2 pref L
  (acc1', acc2')

private def evalLoop (twoK : ℕ) (prev : BTree (List ℕ)) (mask : ℕ) :
    ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ × List ℕ
  | 0, _, _, _, acc1, acc2 => (acc1, acc2)
  | fuel + 1, c, pow2, maskRem, acc1, acc2 =>
      if maskRem % 2 = 1 then
        let (acc1', acc2') := stepMask twoK c (bget prev (mask - pow2)) acc1 acc2
        evalLoop twoK prev mask fuel (c + 1) (2 * pow2) (maskRem / 2) acc1' acc2'
      else
        evalLoop twoK prev mask fuel (c + 1) (2 * pow2) (maskRem / 2) acc1 acc2

private def evalMask (n T k : ℕ) (prev : BTree (List ℕ)) (mask sumM : ℕ) : List ℕ :=
  let cap := min sumM (T - sumM)
  let z := List.replicate (cap + 1) 0
  let (a1, a2) := evalLoop (2 ^ k) prev mask n 1 1 mask z z
  listAdd a1 a2

private def buildAux (n T k : ℕ) (prev : BTree (List ℕ)) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → BTree (List ℕ)
  | _, _, curMask, _, curSum, 0 => BTree.leaf (evalMask n T k prev curMask curSum)
  | 0, _, _, _, _, _ + 1 => BTree.leaf []
  | rem + 1, c, curMask, pow2, curSum, kRem + 1 =>
      if rem + 1 < kRem + 1 then BTree.leaf []
      else
        BTree.node
          (buildAux n T k prev rem (c + 1) curMask (2 * pow2) curSum (kRem + 1))
          (buildAux n T k prev rem (c + 1) (curMask + pow2) (2 * pow2) (curSum + c) kRem)

private def dpTree (n T : ℕ) : ℕ → BTree (List ℕ)
  | 0 => BTree.leaf [0]
  | k + 1 => buildAux n T k (dpTree n T k) n 1 0 1 0 (k + 1)

private def checkLevel (n : ℕ) (t : BTree (List ℕ)) : Bool :=
  let full := 2 ^ n - 1
  let opt := (n + 3) / 2
  let optVal := (bget t (full - 2 ^ (opt - 1))).getD opt 0
  (List.range n).all fun i =>
    let c := i + 1
    (bget t (full - 2 ^ i)).getD c 0 ≤ optVal

private def checkAll12 : Bool :=
  let t9 := dpTree 12 78 9
  let t10 := buildAux 12 78 9 t9 12 1 0 1 0 10
  let t11 := buildAux 12 78 10 t10 12 1 0 1 0 11
  checkLevel 10 t9 && checkLevel 11 t10 && checkLevel 12 t11

private lemma getLastD_eq_getElem (l : List ℕ) (d : ℕ) (hlt : 0 < l.length) :
    l.getLastD d = l[l.length - 1] := by
  induction l generalizing d with
  | nil => simp at hlt
  | cons a t ih =>
      cases t with
      | nil => simp [List.getLastD]
      | cons b bs =>
          rw [List.getLastD_cons, ih a (by simp)]
          simp

private lemma getD_eq_getElem (l : List ℕ) (i d : ℕ) (hi : i < l.length) :
    l.getD i d = l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
      cases i with
      | zero => rfl
      | succ i =>
          simp only [List.getD_cons_succ, List.getElem_cons_succ]
          exact ih i (by simpa using hi)

private lemma maskSum_le_total (n m : ℕ) : maskSum 1 n m ≤ (Finset.Icc 1 n).sum id := by
  rw [maskSum_eq_sum]
  exact Finset.sum_le_sum_of_subset fun x hx => by
    rw [mem_maskToFinset] at hx
    exact Finset.mem_Icc.mpr ⟨hx.1, by omega⟩

private lemma V_ext_of_cap {k T sumS' : ℕ} {S' : Finset ℕ} {L : List ℕ}
    (hcard : S'.card = k) (hsumS' : S'.sum id = sumS') (hsum_le : sumS' ≤ T)
    (hLlen : L.length = min sumS' (T - sumS') + 1)
    (hLget : ∀ q ≤ min sumS' (T - sumS'), L[q]? = some (V k S' q))
    (j : ℕ) (hj : j ≤ T - sumS') :
    (if hjb : j < L.length then L[j]'hjb
     else L.getLastD 0 + (j - (L.length - 1)) * 2 ^ k) = V k S' j := by
  by_cases hjb : j < L.length
  · simp only [hjb, ↓reduceDIte]
    have := hLget j (by omega)
    rw [List.getElem?_eq_getElem hjb] at this
    exact Option.some.inj this
  · simp only [hjb, ↓reduceDIte]
    have hmin_eq : min sumS' (T - sumS') = sumS' := by omega
    have hL1 : L.length - 1 = sumS' := by omega
    have hlast : L.getLastD 0 = V k S' sumS' := by
      rw [getLastD_eq_getElem L 0 (by omega)]
      have hq := hLget sumS' (by omega)
      have hlen_lt : L.length - 1 < L.length := by omega
      rw [List.getElem?_eq_getElem (by omega)] at hq
      have hinj := Option.some.inj hq
      simp_rw [hL1]
      exact hinj
    rw [hlast, hL1]
    have hj_ge : sumS' ≤ j := by omega
    have hv := V_ge_sum k S' hcard (j - sumS')
    rw [hsumS', show sumS' + (j - sumS') = j by omega] at hv
    rw [hv]
    ring

private lemma evalLoop_spec (n T k : ℕ) (hT : (Finset.Icc 1 n).sum id ≤ T)
    (prev : BTree (List ℕ)) (mask : ℕ)
    (hm : mask < 2 ^ n) (hpop : popcount n mask = k + 1)
    (hprev : ∀ m, m < 2 ^ n → popcount n m = k →
      (bget prev m).length = min (maskSum 1 n m) (T - maskSum 1 n m) + 1 ∧
      ∀ d ≤ min (maskSum 1 n m) (T - maskSum 1 n m),
        (bget prev m)[d]? = some (V k (maskToFinset 1 n m) d)) :
    let S := maskToFinset 1 n mask
    let sumM := maskSum 1 n mask
    let cap := min sumM (T - sumM)
    ∀ fuel c pow2 maskRem acc1 acc2,
      c + fuel = n + 1 → 1 ≤ c → pow2 = 2 ^ (c - 1) → maskRem = mask / pow2 →
      acc1.length = cap + 1 → acc2.length = cap + 1 →
      let res := evalLoop (2 ^ k) prev mask fuel c pow2 maskRem acc1 acc2
      res.1.length = cap + 1 ∧ res.2.length = cap + 1 ∧
      ∀ d ≤ cap,
        res.1[d]? = some (max (acc1.getD d 0)
          ((maskToFinset c fuel maskRem).sup fun x => V k (S.erase x) (d + x))) ∧
        res.2[d]? = some (max (acc2.getD d 0)
          ((maskToFinset c fuel maskRem).sup fun x =>
            2 ^ k * min d x + V k (S.erase x) (if x ≤ d then d - x else x - d))) := by
  intro S sumM cap fuel
  have hsum_le : sumM ≤ T := (maskSum_le_total n mask).trans hT
  induction fuel with
  | zero =>
      intro c pow2 maskRem acc1 acc2 _ _ _ _ ha1 ha2
      refine ⟨ha1, ha2, fun d hd => ?_⟩
      simp only [evalLoop, maskToFinset, Finset.sup_empty, Nat.bot_eq_zero]
      have h1 : d < acc1.length := by omega
      have h2 : d < acc2.length := by omega
      rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
        getD_eq_getElem acc1 d 0 h1, getD_eq_getElem acc2 d 0 h2, Nat.max_zero, Nat.max_zero]
      exact ⟨rfl, rfl⟩
  | succ fuel ih =>
      intro c pow2 maskRem acc1 acc2 hcf hc hpow hrem ha1 ha2
      simp only [evalLoop, maskToFinset]
      have hc1 : c - 1 < n := by omega
      have hdiv_step : maskRem / 2 = mask / (2 * pow2) := by
        rw [hrem, Nat.div_div_eq_div_mul, Nat.mul_comm pow2 2]
      by_cases hodd : maskRem % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have hbit : (mask / 2 ^ (c - 1)) % 2 = 1 := by rwa [← hpow, ← hrem]
        obtain ⟨hle, herase⟩ := erase_maskToFinset (offset := 1) hc1 hbit
        have herase' : maskToFinset 1 n (mask - pow2) = S.erase c := by
          rw [hpow, herase, show 1 + (c - 1) = c by omega]
        have hm_sub : mask - pow2 < 2 ^ n := by omega
        have hcS : c ∈ S := by
          rw [mem_maskToFinset]
          exact ⟨hc, by omega, hbit⟩
        have hcardS : S.card = k + 1 := by rw [← popcount_eq_card, hpop]
        have hpop_sub : popcount n (mask - pow2) = k := by
          rw [popcount_eq_card (offset := 1), herase', Finset.card_erase_of_mem hcS, hcardS]
          omega
        have hsum_sub : maskSum 1 n (mask - pow2) = sumM - c := by
          rw [maskSum_eq_sum (offset := 1), herase']
          have hadd : id c + (S.erase c).sum id = S.sum id := Finset.add_sum_erase S id hcS
          change c + (S.erase c).sum id = S.sum id at hadd
          have hsumS : sumM = S.sum id := maskSum_eq_sum 1 n mask
          omega
        have hc_le_sum : c ≤ sumM := by
          have hsumS : sumM = S.sum id := maskSum_eq_sum 1 n mask
          rw [hsumS]
          exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hcS
        have hcard_er : (S.erase c).card = k := by
          rw [Finset.card_erase_of_mem hcS, hcardS]; omega
        have hsum_er : (S.erase c).sum id = sumM - c := by
          rw [← hsum_sub, maskSum_eq_sum 1 n (mask - pow2), herase']
        obtain ⟨hLlen, hLget⟩ := hprev (mask - pow2) hm_sub hpop_sub
        rw [hsum_sub] at hLlen
        rw [hsum_sub, herase'] at hLget
        set L := bget prev (mask - pow2)
        set lastV := L.getLastD 0
        set startCur := lastV + 2 ^ k * (c - L.length)
        set acc1' := zipMaxTail (2 ^ k) startCur acc1 (L.drop c)
        set pref := takeRevExt (2 ^ k) c lastV (L.drop 1) []
        set acc2' := zipMaxB2 (2 ^ k) 0 acc2 pref L
        have hacc1_len : acc1'.length = cap + 1 := by
          simp only [acc1', zipMaxTail_length, ha1]
        have hacc2_len : acc2'.length = cap + 1 := by
          simp only [acc2', zipMaxB2_length, ha2]
        have hstep_eq : stepMask (2 ^ k) c L acc1 acc2 = (acc1', acc2') := rfl
        simp only [hstep_eq]
        obtain ⟨hr1, hr2, hres⟩ := ih (c + 1) (2 * pow2) (maskRem / 2) acc1' acc2'
          (by omega) (by omega)
          (by rw [hpow, show c + 1 - 1 = (c - 1) + 1 by omega, pow_succ'])
          hdiv_step hacc1_len hacc2_len
        refine ⟨hr1, hr2, fun d hd => ?_⟩
        obtain ⟨hr1d, hr2d⟩ := hres d hd
        have hVext := fun (j : ℕ) (hj : j ≤ T - (sumM - c)) =>
          V_ext_of_cap hcard_er hsum_er (by omega) hLlen hLget j hj
        constructor
        · rw [hr1d, Finset.sup_insert]
          have h1d : d < acc1'.length := by omega
          rw [getD_eq_getElem acc1' d 0 h1d]
          have h1d0 : d < acc1.length := by omega
          rw [zipMaxTail_getElem (2 ^ k) startCur acc1 (L.drop c) d h1d0,
            getD_eq_getElem acc1 d 0 h1d0]
          have hv := hVext (d + c) (by omega)
          by_cases hdrop : d < (L.drop c).length
          · have hlt_L : d + c < L.length := by rw [List.length_drop] at hdrop; omega
            simp only [hdrop, ↓reduceDIte, hlt_L] at hv ⊢
            rw [List.getElem_drop]
            have heq_idx : L[c + d] = V k (S.erase c) (d + c) := by
              rw [← hv]; congr 1; omega
            rw [heq_idx, max_assoc]
          · have hge_L : ¬ (d + c < L.length) := by rw [List.length_drop] at hdrop; omega
            simp only [hdrop, ↓reduceDIte, hge_L] at hv ⊢
            have hmul : c - L.length + (d + 1 - (L.drop c).length) = d + c - (L.length - 1) := by
              rw [List.length_drop]; omega
            have heq_tail : startCur + (d + 1 - (L.drop c).length) * 2 ^ k = V k (S.erase c) (d + c) :=
              calc startCur + (d + 1 - (L.drop c).length) * 2 ^ k
                  = lastV + (c - L.length + (d + 1 - (L.drop c).length)) * 2 ^ k := by
                      simp only [startCur]; ring
                _ = lastV + (d + c - (L.length - 1)) * 2 ^ k := by rw [hmul]
                _ = V k (S.erase c) (d + c) := hv
            rw [heq_tail, max_assoc]
        · rw [hr2d, Finset.sup_insert]
          have h2d : d < acc2'.length := by omega
          rw [getD_eq_getElem acc2' d 0 h2d]
          have h2d0 : d < acc2.length := by omega
          have hpref_len : pref.length = c := by
            simp only [pref, takeRevExt_length, List.length_nil, add_zero]
          have hbound : pref.length ≤ d → d - pref.length < L.length := by
            intro hcd; rw [hpref_len] at hcd; omega
          rw [zipMaxB2_getElem (2 ^ k) 0 acc2 pref L d h2d0 hbound,
            getD_eq_getElem acc2 d 0 h2d0]
          by_cases hdp : d < pref.length
          · have hdc : d < c := by omega
            simp only [hdp, ↓reduceDIte, zero_add]
            have hp_get := takeRevExt_getElem (2 ^ k) c lastV (L.drop 1) [] d (by simp; exact hdc)
            simp only [hdc, ↓reduceDIte] at hp_get
            change pref[d]'(by omega) = _ at hp_get
            rw [hp_get]
            have hv := hVext (c - d) (by omega)
            have hnot_le : ¬ c ≤ d := by omega
            simp only [hnot_le, ↓reduceIte, min_eq_left (by omega : d ≤ c)]
            by_cases hidx : c - 1 - d < (L.drop 1).length
            · have hlt_L : c - d < L.length := by rw [List.length_drop] at hidx; omega
              simp only [hidx, ↓reduceDIte, hlt_L] at hv ⊢
              rw [List.getElem_drop]
              have heq_idx : d * 2 ^ k + L[1 + (c - 1 - d)] = 2 ^ k * d + V k (S.erase c) (c - d) := by
                rw [← hv, show L[1 + (c - 1 - d)] = L[c - d] by congr 1; omega]; ring
              rw [heq_idx, max_assoc]
            · have hge_L : ¬ (c - d < L.length) := by rw [List.length_drop] at hidx; omega
              simp only [hidx, ↓reduceDIte, hge_L] at hv ⊢
              rw [List.length_drop] at *
              have heq_tail : d * 2 ^ k + (lastV + (c - d - (L.length - 1)) * 2 ^ k) =
                  2 ^ k * d + V k (S.erase c) (c - d) := by
                rw [← hv]; ring
              rw [heq_tail, max_assoc]
          · have hdc : c ≤ d := by omega
            have hnot_lt : ¬ d < c := by omega
            simp only [hpref_len, zero_add, hdc, ↓reduceIte, min_eq_right hdc]
            rw [dif_neg hnot_lt]
            have hlt_L : d - c < L.length := by omega
            have hv := hVext (d - c) (by omega)
            simp only [hlt_L, ↓reduceDIte] at hv
            have heq_tail : c * 2 ^ k + L[d - c] = 2 ^ k * c + V k (S.erase c) (d - c) := by
              rw [hv]; ring
            rw [heq_tail, max_assoc]
      · simp only [hodd, ↓reduceIte]
        exact ih (c + 1) (2 * pow2) (maskRem / 2) acc1 acc2 (by omega) (by omega)
          (by rw [hpow, show c + 1 - 1 = (c - 1) + 1 by omega, pow_succ'])
          hdiv_step ha1 ha2

private lemma evalMask_spec (n T k : ℕ) (hT : (Finset.Icc 1 n).sum id ≤ T)
    (prev : BTree (List ℕ)) (mask : ℕ)
    (hm : mask < 2 ^ n) (hpop : popcount n mask = k + 1)
    (hprev : ∀ m, m < 2 ^ n → popcount n m = k →
      (bget prev m).length = min (maskSum 1 n m) (T - maskSum 1 n m) + 1 ∧
      ∀ d ≤ min (maskSum 1 n m) (T - maskSum 1 n m),
        (bget prev m)[d]? = some (V k (maskToFinset 1 n m) d)) :
    (evalMask n T k prev mask (maskSum 1 n mask)).length =
      min (maskSum 1 n mask) (T - maskSum 1 n mask) + 1 ∧
    ∀ d ≤ min (maskSum 1 n mask) (T - maskSum 1 n mask),
      (evalMask n T k prev mask (maskSum 1 n mask))[d]? =
        some (V (k + 1) (maskToFinset 1 n mask) d) := by
  set S := maskToFinset 1 n mask
  set sumM := maskSum 1 n mask
  set cap := min sumM (T - sumM)
  have hrep_len : (List.replicate (cap + 1) 0).length = cap + 1 := List.length_replicate
  have hloop := evalLoop_spec n T k hT prev mask hm hpop hprev n 1 1 mask
    (List.replicate (cap + 1) 0) (List.replicate (cap + 1) 0)
    (by omega) le_rfl (by simp) (by simp) hrep_len hrep_len
  set res := evalLoop (2 ^ k) prev mask n 1 1 mask
    (List.replicate (cap + 1) 0) (List.replicate (cap + 1) 0)
  obtain ⟨hr1, hr2, hres⟩ := hloop
  have hlen : (listAdd res.1 res.2).length = cap + 1 := by
    rw [listAdd_length _ _ (by omega), hr1]
  refine ⟨hlen, fun d hd => ?_⟩
  rw [show evalMask n T k prev mask sumM = listAdd res.1 res.2 by rfl]
  rw [List.getElem?_eq_getElem (by omega), listAdd_getElem res.1 res.2 (by omega) d (by omega)]
  obtain ⟨h1, h2⟩ := hres d hd
  rw [List.getElem?_eq_getElem (by omega)] at h1 h2
  have h1' := Option.some.inj h1
  have h2' := Option.some.inj h2
  have hrep0 : (List.replicate (cap + 1) 0).getD d 0 = 0 := by
    rw [getD_eq_getElem _ _ _ (by simp; omega)]
    simp
  have hmask_id : maskToFinset 1 n mask = S := rfl
  have hcardS : S.card = k + 1 := by rw [← popcount_eq_card, hpop]
  rw [h1', h2', hrep0, Nat.zero_max, Nat.zero_max, hmask_id, V_succ k S hcardS d]

private lemma maskSum_zero (offset len : ℕ) : maskSum offset len 0 = 0 := by
  induction len generalizing offset with
  | zero => rfl
  | succ len ih => simp [maskSum, ih]

private lemma buildAux_spec (n T k : ℕ) (prev : BTree (List ℕ)) :
    ∀ rem c curMask pow2 curSum kRem,
      rem + c = n + 1 → pow2 = 2 ^ (c - 1) → 1 ≤ c →
      ∀ m, m < 2 ^ rem → popcount rem m = kRem →
        bget (buildAux n T k prev rem c curMask pow2 curSum kRem) m =
          evalMask n T k prev (curMask + pow2 * m) (curSum + maskSum c rem m) := by
  intro rem
  induction rem with
  | zero =>
      intro c curMask pow2 curSum kRem _ _ _ m hm hpop
      have hm0 : m = 0 := by simpa using hm
      subst hm0
      cases kRem with
      | zero => simp [buildAux, bget, maskSum]
      | succ kRem => simp [popcount] at hpop
  | succ rem ih =>
      intro c curMask pow2 curSum kRem hrc hpow hc m hm hpop
      cases kRem with
      | zero =>
          have hm0 : m = 0 := popcount_eq_zero hm hpop
          subst hm0
          rw [maskSum_zero, add_zero]
          simp [buildAux, bget]
      | succ kRem =>
          have hcard : kRem + 1 ≤ rem + 1 := by
            have := popcount_eq_card c (rem + 1) m
            rw [hpop] at this
            have hle : (maskToFinset c (rem + 1) m).card ≤ rem + 1 := by
              have hsub : maskToFinset c (rem + 1) m ⊆ Finset.Ico c (c + (rem + 1)) := by
                intro x hx
                rw [mem_maskToFinset] at hx
                exact Finset.mem_Ico.mpr ⟨hx.1, hx.2.1⟩
              simpa using Finset.card_le_card hsub
            omega
          have hnot : ¬ rem + 1 < kRem + 1 := by omega
          simp only [buildAux, if_neg hnot, bget]
          have hm2 : m / 2 < 2 ^ rem := by rw [pow_succ'] at hm; omega
          by_cases heven : m % 2 = 0
          · simp only [heven, ↓reduceIte]
            have hpop2 : popcount rem (m / 2) = kRem + 1 := by
              simp only [popcount, show ¬ m % 2 = 1 by omega, ↓reduceIte, zero_add] at hpop
              exact hpop
            rw [ih (c + 1) curMask (2 * pow2) curSum (kRem + 1) (by omega)
              (by rw [hpow, show c + 1 - 1 = (c - 1) + 1 by omega, pow_succ']) (by omega)
              (m / 2) hm2 hpop2]
            have hms : maskSum c (rem + 1) m = maskSum (c + 1) rem (m / 2) := by
              simp [maskSum, show ¬ m % 2 = 1 by omega]
            have hm_eq : curMask + 2 * pow2 * (m / 2) = curMask + pow2 * m := by
              have : 2 * (m / 2) = m := by omega
              calc curMask + 2 * pow2 * (m / 2)
                  = curMask + pow2 * (2 * (m / 2)) := by ring
                _ = curMask + pow2 * m := by rw [this]
            rw [hms, hm_eq]
          · have hodd : m % 2 = 1 := by omega
            simp only [show ¬ m % 2 = 0 by omega, ↓reduceIte]
            have hpop2 : popcount rem (m / 2) = kRem := by
              simp only [popcount, hodd, ↓reduceIte] at hpop
              omega
            rw [ih (c + 1) (curMask + pow2) (2 * pow2) (curSum + c) kRem (by omega)
              (by rw [hpow, show c + 1 - 1 = (c - 1) + 1 by omega, pow_succ']) (by omega)
              (m / 2) hm2 hpop2]
            have hms : maskSum c (rem + 1) m = c + maskSum (c + 1) rem (m / 2) := by
              simp [maskSum, hodd]
            have hm_eq : curMask + pow2 + 2 * pow2 * (m / 2) = curMask + pow2 * m := by
              have : 2 * (m / 2) + 1 = m := by omega
              calc curMask + pow2 + 2 * pow2 * (m / 2)
                  = curMask + pow2 * (2 * (m / 2) + 1) := by ring
                _ = curMask + pow2 * m := by rw [this]
            rw [hms, hm_eq, add_assoc]

private lemma dpTree_spec (n T k : ℕ) (hT : (Finset.Icc 1 n).sum id ≤ T) :
    ∀ m, m < 2 ^ n → popcount n m = k →
      (bget (dpTree n T k) m).length = min (maskSum 1 n m) (T - maskSum 1 n m) + 1 ∧
      ∀ d ≤ min (maskSum 1 n m) (T - maskSum 1 n m),
        (bget (dpTree n T k) m)[d]? = some (V k (maskToFinset 1 n m) d) := by
  induction k with
  | zero =>
      intro m hm hpop
      have hm0 : m = 0 := popcount_eq_zero hm hpop
      subst hm0
      have hsum0 : maskSum 1 n 0 = 0 := maskSum_zero 1 n
      have hset0 : maskToFinset 1 n 0 = ∅ := by
        ext x; rw [mem_maskToFinset]; simp
      simp only [dpTree, bget, hsum0, Nat.zero_min, List.length_singleton, Nat.zero_add, hset0]
      refine ⟨trivial, fun d hd => ?_⟩
      have hd0 : d = 0 := by omega
      subst hd0
      simp [V_zero]
  | succ k ih =>
      intro m hm hpop
      simp only [dpTree]
      rw [buildAux_spec n T k (dpTree n T k) n 1 0 1 0 (k + 1) rfl (by simp) le_rfl m hm hpop]
      simp only [zero_add, one_mul]
      exact evalMask_spec n T k hT (dpTree n T k) m hm hpop ih

private lemma maskToFinset_of_lt {N n m : ℕ} (hn : n ≤ N) (hm : m < 2 ^ n) :
    maskToFinset 1 N m = maskToFinset 1 n m := by
  ext c
  simp only [mem_maskToFinset]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, h3⟩
    by_contra hge
    have hpow : 2 ^ n ≤ 2 ^ (c - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hdiv : m / 2 ^ (c - 1) = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hm hpow)
    omega
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by omega, h3⟩

private lemma checkLevel_sound {N T n : ℕ} (hN : n ≤ N) (hT : (Finset.Icc 1 N).sum id ≤ T)
    (hn : 4 ≤ n) (hchk : checkLevel n (dpTree N T (n - 1)) = true) :
    ∀ c ∈ Finset.Icc 1 n,
      U (n - 1) ((Finset.Icc 1 n).erase c) c 0 ≤
        U (n - 1) ((Finset.Icc 1 n).erase ((n + 3) / 2)) ((n + 3) / 2) 0 := by
  intro c hc
  rw [Finset.mem_Icc] at hc
  have hall := List.all_eq_true.mp hchk
  set t := dpTree N T (n - 1)
  set full := 2 ^ n - 1
  set opt := (n + 3) / 2
  have hopt_range : 1 ≤ opt ∧ opt ≤ n := by omega
  have hicc_card : (Finset.Icc 1 n).card = n := by simp
  have hcheck_c : (bget t (full - 2 ^ (c - 1))).getD c 0 ≤
      (bget t (full - 2 ^ (opt - 1))).getD opt 0 := by
    have hmem : c - 1 ∈ List.range n := List.mem_range.mpr (by omega)
    have hspec := hall (c - 1) hmem
    simpa [checkLevel, t, full, opt, show c - 1 + 1 = c by omega] using decide_eq_true_eq.mp hspec
  have get_eq_V : ∀ x, 1 ≤ x → x ≤ n →
      (bget t (full - 2 ^ (x - 1))).getD x 0 = V (n - 1) ((Finset.Icc 1 n).erase x) x := by
    intro x hx1 hxn
    obtain ⟨hle, herase⟩ := erase_full_maskToFinset (n := n) (i := x - 1) (by omega)
    have hlt_n : full - 2 ^ (x - 1) < 2 ^ n := by
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by omega)
      have h2 : 1 ≤ 2 ^ (x - 1) := Nat.one_le_pow _ _ (by omega)
      omega
    have hlt_N : full - 2 ^ (x - 1) < 2 ^ N :=
      lt_of_lt_of_le hlt_n (Nat.pow_le_pow_right (by omega) hN)
    have herase' : maskToFinset 1 N (full - 2 ^ (x - 1)) = (Finset.Icc 1 n).erase x := by
      rw [maskToFinset_of_lt hN hlt_n]
      have hx_eq : x = x - 1 + 1 := by omega
      calc maskToFinset 1 n (full - 2 ^ (x - 1))
          = (Finset.Icc 1 n).erase (x - 1 + 1) := herase
        _ = (Finset.Icc 1 n).erase x := by rw [← hx_eq]
    have hx_mem : x ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hx1, hxn⟩
    have hpop : popcount N (full - 2 ^ (x - 1)) = n - 1 := by
      rw [popcount_eq_card (offset := 1), herase', Finset.card_erase_of_mem hx_mem, hicc_card]
    obtain ⟨hLlen, hLget⟩ := dpTree_spec N T (n - 1) hT (full - 2 ^ (x - 1)) hlt_N hpop
    have hsum_eq : maskSum 1 N (full - 2 ^ (x - 1)) = ((Finset.Icc 1 n).erase x).sum id := by
      rw [maskSum_eq_sum (offset := 1), herase']
    have hx_le_sum : x ≤ ((Finset.Icc 1 n).erase x).sum id := by
      by_cases hxn' : x = n
      · subst hxn'
        have h1 : 1 ∈ (Finset.Icc 1 x).erase x := Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        have h2 : x - 1 ∈ (Finset.Icc 1 x).erase x := Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        have hne : (1 : ℕ) ≠ x - 1 := by omega
        have hsub : ({1, x - 1} : Finset ℕ) ⊆ (Finset.Icc 1 x).erase x := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hsum_sub := Finset.sum_le_sum_of_subset_of_nonneg (f := id) hsub (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_pair hne] at hsum_sub
        change 1 + (x - 1) ≤ ((Finset.Icc 1 x).erase x).sum id at hsum_sub
        omega
      · have hn_mem : n ∈ (Finset.Icc 1 n).erase x :=
          Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
        exact hxn.trans (Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hn_mem)
    have hx_le_rem : x ≤ T - ((Finset.Icc 1 n).erase x).sum id := by
      have hadd := Finset.add_sum_erase (Finset.Icc 1 n) id hx_mem
      change x + ((Finset.Icc 1 n).erase x).sum id = (Finset.Icc 1 n).sum id at hadd
      have hsub : (Finset.Icc 1 n).sum id ≤ (Finset.Icc 1 N).sum id :=
        Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hN)
      omega
    have hx_le_cap : x ≤ min (maskSum 1 N (full - 2 ^ (x - 1))) (T - maskSum 1 N (full - 2 ^ (x - 1))) := by
      rw [hsum_eq]; exact le_min hx_le_sum hx_le_rem
    have hopt := hLget x hx_le_cap
    rw [herase'] at hopt
    have hlen_x : x < (bget t (full - 2 ^ (x - 1))).length := by
      rw [hLlen]; exact Nat.lt_succ_of_le hx_le_cap
    rw [getD_eq_getElem _ _ _ hlen_x]
    exact Option.some.inj ((List.getElem?_eq_getElem hlen_x).symm.trans hopt)
  rw [get_eq_V c hc.1 hc.2, get_eq_V opt hopt_range.1 hopt_range.2] at hcheck_c
  simpa [V] using hcheck_c

private lemma checkAll12_ok : checkAll12 = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a391791_R1.H1 := by
  intro n hn1 hn2 c hc
  have hall := checkAll12_ok
  simp only [checkAll12, Bool.and_eq_true] at hall
  have h10 : checkLevel 10 (dpTree 12 78 9) = true := hall.1.1
  have h11 : checkLevel 11 (dpTree 12 78 10) = true := hall.1.2
  have h12 : checkLevel 12 (dpTree 12 78 11) = true := hall.2
  have hT : (Finset.Icc 1 12).sum id ≤ 78 := by decide
  interval_cases n
  · exact checkLevel_sound (by omega) hT (by omega) h10 c hc
  · exact checkLevel_sound (by omega) hT (by omega) h11 c hc
  · exact checkLevel_sound (by omega) hT (by omega) h12 c hc
