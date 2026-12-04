import FormalConjectures.Wikipedia.MinimalPrime

namespace MP10

private def pats : List (List ℕ) :=
  [[2], [3], [5], [7], [1, 1], [9, 1], [1, 4], [1, 6], [9, 8], [9, 0, 4],
   [9, 4, 4], [9, 9, 4], [1, 8, 8], [1, 9, 9], [9, 6, 4, 6], [9, 4, 9, 6], [1, 0, 0, 9],
   [9, 4, 0, 9], [9, 4, 6, 9], [9, 4, 9, 9], [9, 4, 6, 0, 6], [9, 4, 6, 6, 6, 6],
   [9, 6, 6, 6, 4, 9], [9, 4, 0, 0, 0, 0, 0, 6], [9, 4, 0, 0, 0, 0, 6, 6], [9, 4, 0, 0, 0, 6, 6, 6]]

private def lval : List ℕ → ℕ
  | [] => 0
  | h :: t => h + 10 * lval t

private def mlist : List ℕ := pats.map lval

private lemma lval_eq (L : List ℕ) : lval L = Nat.ofDigits 10 L := by
  induction L with | nil => rfl | cons h t ih => simp [lval, Nat.ofDigits_cons, ih]

private def isSub : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a = b then isSub as bs else isSub (a :: as) bs

private lemma isSub_sound : ∀ (b a : List ℕ), isSub a b = true → a.Sublist b
  | [], [], _ => .slnil
  | [], _ :: _, h => by simp [isSub] at h
  | _ :: _, [], _ => List.nil_sublist _
  | y :: ys, x :: xs, h => by
      simp only [isSub] at h; split_ifs at h with hxy
      · subst hxy; exact (isSub_sound ys xs h).cons₂ x
      · exact (isSub_sound ys (x :: xs) h).cons y

private def hasFac (n : ℕ) : Bool := (List.range' 2 298).any fun d => n % d == 0 && decide (d < n)

private lemma hasFac_sound {n : ℕ} (h : hasFac n = true) : ¬n.Prime := by
  simp only [hasFac, List.any_eq_true, List.mem_range', Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨d, ⟨i, hi, rfl⟩, hm, hlt⟩ := h
  exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hm) (by omega) hlt

private def chk (L : List ℕ) : Bool := pats.any (fun P => isSub P L) || decide (lval L < 2) || hasFac (lval L)

private lemma chk_sound {L : List ℕ} (hp : (lval L).Prime) (hav : ∀ P ∈ pats, ¬P.Sublist L) (h : chk L = true) : False := by
  simp only [chk, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  rcases h with (⟨P, hP, hs⟩ | h2) | hf
  · exact hav P hP (isSub_sound _ _ hs)
  · have := hp.two_le; omega
  · exact hasFac_sound hf hp

private def allL (A : List ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => [] :: A.flatMap fun a => (allL A n).map (a :: ·)

private lemma mem_allL (A : List ℕ) : ∀ (n : ℕ) (u : List ℕ), (∀ x ∈ u, x ∈ A) → u.length ≤ n → u ∈ allL A n
  | 0, [], _, _ => by simp [allL]
  | 0, _ :: _, _, hl => by simp at hl
  | _ + 1, [], _, _ => by simp [allL]
  | n + 1, x :: xs, hu, hl => by
      simp only [allL, List.mem_cons, List.mem_flatMap, List.mem_map]
      exact Or.inr ⟨x, hu x (by simp), xs, mem_allL A n xs (fun y hy => hu y (by simp [hy])) (by simp at hl; omega), rfl⟩

private lemma mlist_prime : ∀ q ∈ mlist, q.Prime := by
  intro q hq
  have : q ∈ [2, 3, 5, 7, 11, 19, 41, 61, 89, 409, 449, 499, 881, 991, 6469, 6949, 9001,
    9049, 9649, 9949, 60649, 666649, 946669, 60000049, 66000049, 66600049] := by
    simpa only [show mlist = [2, 3, 5, 7, 11, 19, 41, 61, 89, 409, 449, 499, 881, 991, 6469, 6949, 9001,
      9049, 9649, 9949, 60649, 666649, 946669, 60000049, 66000049, 66600049] by decide] using hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma pats_ok : pats.all (fun P => P.all (fun x => decide (x < 10)) && (P.getLast? != some 0) && (P != [])) = true := by decide
private lemma enum1 : (allL [0, 9] 2).all (fun w => chk (1 :: w)) = true := by decide +kernel
private lemma enum2 : (allL [0, 6] 7).all (fun u => chk (9 :: 4 :: u)) = true := by decide +kernel
private lemma enum3 : ([0, 1, 2].all fun a => (allL [0, 9] 1).all fun u => chk (9 :: (List.replicate a 6 ++ 4 :: u))) = true := by decide +kernel
private lemma minimality : pats.all (fun P => P.sublists.all fun l => l.isEmpty || (l.getLast? == some 0) ||
    (lval l == lval P) || decide (lval l < 2) || hasFac (lval l)) = true := by decide +kernel

private lemma pats_digits {P : List ℕ} (hP : P ∈ pats) : Nat.digits 10 (lval P) = P := by
  have h := pats_ok
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h1, h2⟩, _⟩ := h P hP
  rw [lval_eq]; exact Nat.digits_ofDigits 10 (by norm_num) P h1 fun hne hl => h2 (by rw [List.getLast?_eq_getLast hne, hl])

private lemma classify (L : List ℕ) (hp : (lval L).Prime) (hnot : lval L ∉ mlist)
    (hav : ∀ P ∈ pats, ¬P.Sublist L) (hlt : ∀ x ∈ L, x < 10) (hlast : ∀ h : L ≠ [], L.getLast h ≠ 0) : False := by
  have hck {L'} (e : L' = L) (h : chk L' = true) : False := by subst e; exact chk_sound hp hav h
  have smod (w : List ℕ) (h : ∀ x ∈ w, x = 0 ∨ x = 4 ∨ x = 6 ∨ x = 8 ∨ x = 9) : w.sum % 3 = (w.count 4 + 2 * w.count 8) % 3 := by
    induction w with
    | nil => simp
    | cons x t ih => have := ih fun y hy => h y (by simp [hy]); rcases h x (by simp) with rfl | rfl | rfl | rfl | rfl <;> simp [List.count_cons] <;> omega
  have len2 {a b : ℕ} (hab : a ≠ b) (w : List ℕ) (h : ∀ x ∈ w, x = a ∨ x = b) : w.length = w.count a + w.count b := by
    induction w with
    | nil => simp
    | cons x t ih => have := ih fun y hy => h y (by simp [hy]); rcases h x (by simp) with rfl | rfl <;> simp [List.count_cons, hab, hab.symm] <;> omega
  have h3 : ¬3 ∣ lval L := fun h => hnot ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h ▸ (by decide : 3 ∈ mlist))
  have h2 : ¬2 ∣ lval L := fun h => hnot ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h ▸ (by decide : 2 ∈ mlist))
  have hsum : ¬3 ∣ L.sum := fun h => h3 (by rw [Nat.three_dvd_iff, lval_eq, Nat.digits_ofDigits 10 (by norm_num) L hlt hlast]; exact h)
  have nm (d) (hd : [d] ∈ pats) : d ∉ L := fun hm => hav [d] hd (List.singleton_sublist.mpr hm)
  have n2 := nm 2 (by decide); have n3 := nm 3 (by decide); have n5 := nm 5 (by decide); have n7 := nm 7 (by decide)
  obtain ⟨d, w, rfl⟩ := List.exists_cons_of_ne_nil (l := L) fun h => Nat.not_prime_zero (by rw [h] at hp; exact hp)
  have hd10 : d < 10 := hlt d (by simp)
  have : d ≠ 2 ∧ d ≠ 3 ∧ d ≠ 5 ∧ d ≠ 7 := ⟨fun e => n2 (e ▸ by simp), fun e => n3 (e ▸ by simp), fun e => n5 (e ▸ by simp), fun e => n7 (e ▸ by simp)⟩
  have hwm (x) (hx : x ∈ w) : x < 10 ∧ x ≠ 2 ∧ x ≠ 3 ∧ x ≠ 5 ∧ x ≠ 7 :=
    ⟨hlt x (by simp [hx]), fun e => n2 (by simp [e ▸ hx]), fun e => n3 (by simp [e ▸ hx]), fun e => n5 (by simp [e ▸ hx]), fun e => n7 (by simp [e ▸ hx])⟩
  have hd19 : d = 1 ∨ d = 9 := by change ¬2 ∣ (d + 10 * lval w) at h2; omega
  rcases hd19 with rfl | rfl
  · have n1 : 1 ∉ w := fun h => hav [1, 1] (by decide) ((List.singleton_sublist.mpr h).cons₂ 1)
    have n4 : 4 ∉ w := fun h => hav [1, 4] (by decide) ((List.singleton_sublist.mpr h).cons₂ 1)
    have n6 : 6 ∉ w := fun h => hav [1, 6] (by decide) ((List.singleton_sublist.mpr h).cons₂ 1)
    have hal (x) (hx : x ∈ w) : x = 0 ∨ x = 8 ∨ x = 9 := by
      have := hwm x hx; have : x ≠ 1 := fun e => n1 (e ▸ hx); have : x ≠ 4 := fun e => n4 (e ▸ hx); have : x ≠ 6 := fun e => n6 (e ▸ hx); omega
    have hc4 : w.count 4 = 0 := List.count_eq_zero_of_not_mem n4
    have hc8 : w.count 8 ≤ 1 := not_not.mp fun hc => hav [1, 8, 8] (by decide) (((List.replicate_sublist_iff (n := 2) (a := 8)).mpr (by omega)).cons₂ 1)
    by_cases h8 : 8 ∈ w
    · have := List.count_pos_iff.mpr h8
      have := smod w fun x hx => by rcases hal x hx with h | h | h <;> simp [h]
      apply hsum; rw [List.sum_cons]; omega
    · have hal2 (x) (hx : x ∈ w) : x = 0 ∨ x = 9 := (hal x hx).elim Or.inl fun h => h.elim (fun e => absurd (e ▸ hx) h8) Or.inr
      have hc9 : w.count 9 ≤ 1 := not_not.mp fun hc => hav [1, 9, 9] (by decide) (((List.replicate_sublist_iff (n := 2) (a := 9)).mpr (by omega)).cons₂ 1)
      have hc0 : w.count 0 ≤ 1 := not_not.mp fun hc => by
        rcases List.eq_nil_or_concat w with rfl | ⟨t, b, hw⟩; · simp at hc
        rw [List.concat_eq_append] at hw; subst hw
        have hb : b ≠ 0 := by simpa using hlast (by simp)
        have hb9 : b = 9 := (hal2 b (by simp)).resolve_left hb; subst hb9
        have hct : 2 ≤ t.count 0 := by simp [List.count_append] at hc; omega
        exact hav [1, 0, 0, 9] (by decide) (((List.replicate_sublist_iff.mpr hct).append (.refl [9])).cons₂ 1)
      have := len2 (by decide : (0 : ℕ) ≠ 9) w hal2
      exact hck rfl (List.all_eq_true.mp enum1 w (mem_allL _ _ _ (fun x hx => by rcases hal2 x hx with h | h <;> simp [h]) (by omega)))
  · have n1 : 1 ∉ w := fun h => hav [9, 1] (by decide) ((List.singleton_sublist.mpr h).cons₂ 9)
    have n8 : 8 ∉ w := fun h => hav [9, 8] (by decide) ((List.singleton_sublist.mpr h).cons₂ 9)
    have hal (x) (hx : x ∈ w) : x = 0 ∨ x = 4 ∨ x = 6 ∨ x = 9 := by
      have := hwm x hx; have : x ≠ 1 := fun e => n1 (e ▸ hx); have : x ≠ 8 := fun e => n8 (e ▸ hx); omega
    have hc8 : w.count 8 = 0 := List.count_eq_zero_of_not_mem n8
    have hc4 : w.count 4 ≤ 1 := not_not.mp fun hc => hav [9, 4, 4] (by decide) (((List.replicate_sublist_iff (n := 2) (a := 4)).mpr (by omega)).cons₂ 9)
    by_cases h4 : 4 ∈ w
    · obtain ⟨v, u, rfl⟩ := List.append_of_mem h4
      have hcnt : (v ++ 4 :: u).count 4 = v.count 4 + u.count 4 + 1 := by rw [List.count_append, List.count_cons_self]; omega
      have v4 : 4 ∉ v := fun h => by have := List.count_pos_iff.mpr h; omega
      have u4 : 4 ∉ u := fun h => by have := List.count_pos_iff.mpr h; omega
      have hv6 (x) (hx : x ∈ v) : x = 6 := by
        rcases hal x (by simp [hx]) with rfl | rfl | rfl | rfl
        · exact absurd (((List.singleton_sublist.mpr hx).append (by simp : [4].Sublist (4 :: u))).cons₂ 9) (hav [9, 0, 4] (by decide))
        · exact absurd hx v4
        · rfl
        · exact absurd (((List.singleton_sublist.mpr hx).append (by simp : [4].Sublist (4 :: u))).cons₂ 9) (hav [9, 9, 4] (by decide))
      have hv : v = List.replicate v.length 6 := List.eq_replicate_iff.mpr ⟨rfl, hv6⟩
      have hu (x) (hx : x ∈ u) : x = 0 ∨ x = 6 ∨ x = 9 := by rcases hal x (by simp [hx]) with h | rfl | h | h <;> first | exact absurd hx u4 | tauto
      rcases List.eq_nil_or_concat u with rfl | ⟨t, e, hue⟩
      · rw [hv] at hp
        have h7l (a : ℕ) : lval (List.replicate a 6 ++ [4]) % 7 = 4 ∧ 4 ≤ lval (List.replicate a 6 ++ [4]) := by
          induction a with | zero => simp [lval] | succ n ih => rw [List.replicate_succ, List.cons_append, lval]; omega
        have := h7l v.length
        have hlv : lval (9 :: (List.replicate v.length 6 ++ [4])) = 9 + 10 * lval (List.replicate v.length 6 ++ [4]) := rfl
        have h7 : 7 ∣ lval (9 :: (List.replicate v.length 6 ++ [4])) := by rw [hlv]; omega
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h7; rw [hlv] at this; omega
      · rw [List.concat_eq_append] at hue; subst hue
        have he0 : e ≠ 0 := by simpa using hlast (by simp)
        by_cases h6 : 6 ∈ t ++ [e]
        · have hvnil : v = [] := by
            rcases List.eq_nil_or_concat v with rfl | ⟨s, y, hy⟩; · rfl
            rw [List.concat_eq_append] at hy; have hy6 := hv6 y (by simp [hy])
            exact (hav [9, 6, 4, 6] (by decide) (((List.singleton_sublist.mpr (by simp [hy, hy6])).append ((List.singleton_sublist.mpr h6).cons₂ 4)).cons₂ 9)).elim
          subst hvnil
          have pair (l : List ℕ) (hx : 6 ∈ l) (hy : 9 ∈ l) : [6, 9].Sublist l ∨ [9, 6].Sublist l := by
            induction l with
            | nil => simp at hx
            | cons z ts ih =>
              rw [List.mem_cons] at hx hy
              rcases hx with rfl | hx <;> rcases hy with h | hy
              · omega
              · exact Or.inl ((List.singleton_sublist.mpr hy).cons_cons 6)
              · subst h; exact Or.inr ((List.singleton_sublist.mpr hx).cons_cons 9)
              · exact (ih hx hy).imp (·.cons z) (·.cons z)
          have n9 : 9 ∉ t ++ [e] := fun h9 => (pair _ h6 h9).elim (fun h => hav [9, 4, 6, 9] (by decide) ((h.cons₂ 4).cons₂ 9))
            (fun h => hav [9, 4, 9, 6] (by decide) ((h.cons₂ 4).cons₂ 9))
          have hal2 (x) (hx : x ∈ t ++ [e]) : x = 0 ∨ x = 6 := (hu x hx).elim Or.inl fun h => h.elim Or.inr fun h' => absurd (h' ▸ hx) n9
          have he6 : e = 6 := (hal2 e (by simp)).resolve_left he0; subst he6
          have hc6 : (t ++ [6]).count 6 ≤ 3 := not_not.mp fun hc => hav [9, 4, 6, 6, 6, 6] (by decide) ((((List.replicate_sublist_iff (n := 4) (a := 6)).mpr (by omega)).cons₂ 4).cons₂ 9)
          have hc0 : (t ++ [6]).count 0 ≤ 4 := not_not.mp fun hc => by
            have hct : 5 ≤ t.count 0 := by simp [List.count_append] at hc; omega
            exact hav [9, 4, 0, 0, 0, 0, 0, 6] (by decide) ((((List.replicate_sublist_iff.mpr hct).append (.refl [6])).cons₂ 4).cons₂ 9)
          have := len2 (by decide : (0 : ℕ) ≠ 6) _ hal2
          exact hck (L' := 9 :: 4 :: (t ++ [6])) (by simp) (List.all_eq_true.mp enum2 _ (mem_allL _ _ _ (fun x hx => by rcases hal2 x hx with h | h <;> simp [h]) (by omega)))
        · have hal2 (x) (hx : x ∈ t ++ [e]) : x = 0 ∨ x = 9 := (hu x hx).elim Or.inl fun h => h.elim (fun h' => absurd (h' ▸ hx) h6) Or.inr
          have he9 : e = 9 := (hal2 e (by simp)).resolve_left he0; subst he9
          have hc9 : (t ++ [9]).count 9 ≤ 1 := not_not.mp fun hc => hav [9, 4, 9, 9] (by decide)
            (((((List.replicate_sublist_iff (n := 2) (a := 9)).mpr (by omega)).cons₂ 4).trans (List.sublist_append_right v _)).cons₂ 9)
          have hc0 : (t ++ [9]).count 0 = 0 := not_not.mp fun hc => by
            have h0 : 0 ∈ t := by have : 0 ∈ t ++ [9] := List.count_pos_iff.mp (by omega); simpa using this
            exact hav [9, 4, 0, 9] (by decide) (((((List.singleton_sublist.mpr h0).append (.refl [9])).cons₂ 4).trans (List.sublist_append_right v _)).cons₂ 9)
          have := len2 (by decide : (0 : ℕ) ≠ 9) _ hal2
          have ha : v.length ≤ 2 := not_not.mp fun hc => hav [9, 6, 6, 6, 4, 9] (by decide)
            ((((List.replicate_sublist_iff (n := 3) (a := 6)).mpr (by rw [hv, List.count_replicate_self]; omega)).append ((List.singleton_sublist.mpr (by simp : 9 ∈ t ++ [9])).cons₂ 4)).cons₂ 9)
          have he3 := enum3; simp only [List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false] at he3
          exact hck (by rw [← hv]) (he3 v.length (by omega) _ (mem_allL _ _ _ (fun x hx => by rcases hal2 x hx with h | h <;> simp [h]) (by omega)))
    · have hc4' := List.count_eq_zero_of_not_mem h4
      have := smod w fun x hx => by rcases hal x hx with h | h | h | h <;> simp [h]
      apply hsum; rw [List.sum_cons]; omega

end MP10

open MP10 in
theorem OMA.solution : type_of% @MinimalPrime.base_ten_minimal_primes_card := by
  have key (p : ℕ) : MinimalPrime.IsMinimalPrimeInBase 10 p ↔ p ∈ mlist := by
    refine ⟨fun ⟨_, hp, hmin⟩ => not_not.mp fun hnot => ?_, fun hp => ⟨by norm_num, mlist_prime p hp, fun ⟨q, hq, hqp, hsub⟩ => ?_⟩⟩
    · have hval : lval (Nat.digits 10 p) = p := by rw [lval_eq, Nat.ofDigits_digits]
      exact classify (Nat.digits 10 p) (hval.symm ▸ hp) (hval.symm ▸ hnot)
        (fun P hP hsub => hmin ⟨lval P, mlist_prime _ (List.mem_map_of_mem hP), fun he => hnot (he ▸ List.mem_map_of_mem hP), (pats_digits hP).symm ▸ hsub⟩)
        (fun _ hx => Nat.digits_lt_base (by norm_num) hx) (fun _ => Nat.getLast_digit_ne_zero 10 hp.ne_zero)
    · obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hp; rw [pats_digits hP] at hsub
      have h := (List.all_eq_true.mp (List.all_eq_true.mp minimality P hP) _ (List.mem_sublists.mpr hsub))
      rw [show lval (Nat.digits 10 q) = q by rw [lval_eq, Nat.ofDigits_digits]] at h
      simp only [Bool.or_eq_true, List.isEmpty_iff, beq_iff_eq, decide_eq_true_eq] at h
      rcases h with (((h | h) | h) | h) | h
      · exact Nat.digits_ne_nil_iff_ne_zero.mpr hq.ne_zero h
      · exact Nat.getLast_digit_ne_zero 10 hq.ne_zero (Option.some_injective _ (List.getLast?_eq_getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hq.ne_zero) ▸ h))
      · exact hqp h
      · have := hq.two_le; omega
      · exact hasFac_sound h hq
  rw [show {p | MinimalPrime.IsMinimalPrimeInBase 10 p} = (mlist.toFinset : Set ℕ) by ext; simp [key], Set.ncard_coe_finset]; decide
