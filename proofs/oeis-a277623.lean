import OMAStatements.S_oeis_a277623

namespace OEISA277623Proof

open OMA.S_oeis_a277623

private lemma consume_le_nine {s d r : ℕ} (hs : s ≤ 9) (hd : d < 10)
    (h : consume s d = some r) : r ≤ 9 := by
  unfold consume at h
  split_ifs at h <;> simp_all <;> omega

private lemma foldl_consume_none (l : List ℕ) :
    l.foldl (fun state digit => state.bind (consume · digit)) none = none := by
  induction l with
  | nil => rfl
  | cons d ds ih => simpa [List.foldl_cons] using ih

private lemma foldl_consume_le_nine :
    ∀ (l : List ℕ) {s r : ℕ}, s ≤ 9 → (∀ d ∈ l, d < 10) →
      l.foldl (fun state digit => state.bind (consume · digit)) (some s) = some r → r ≤ 9
  | [], s, r, hs, _, h => by simp_all
  | d :: ds, s, r, hs, hl, h => by
    simp only [List.foldl_cons, Option.bind_some] at h
    have hd : d < 10 := hl d (by simp)
    have hds : ∀ x ∈ ds, x < 10 := fun x hx => hl x (by simp [hx])
    cases hcs : consume s d with
    | none =>
      rw [hcs, foldl_consume_none] at h
      simp at h
    | some s' =>
      rw [hcs] at h
      exact foldl_consume_le_nine ds (consume_le_nine hs hd hcs) hds h

private lemma foldl_consume_even_last (l : List ℕ) {s d r : ℕ}
    (hs : s ≤ 9) (hl : ∀ x ∈ l, x < 10) (hdEven : Even d)
    (h : (l ++ [d]).foldl (fun state digit => state.bind (consume · digit)) (some s) = some r) :
    r ≤ 8 := by
  rw [List.foldl_append] at h
  simp only [List.foldl_cons, List.foldl_nil] at h
  cases hf : l.foldl (fun state digit => state.bind (consume · digit)) (some s) with
  | none =>
    rw [hf] at h
    simp at h
  | some mid =>
    rw [hf] at h
    simp only [Option.bind_some] at h
    have hmid : mid ≤ 9 := foldl_consume_le_nine l hs hl hf
    unfold consume at h
    split_ifs at h <;> simp_all [Nat.not_odd_iff_even.mpr hdEven] <;> omega

private def alt0 : ℕ → List ℕ
  | 0 => [1]
  | r + 1 => 1 :: 0 :: alt0 r

private def altEven : ℕ → List ℕ
  | 0 => [0, 1]
  | r + 1 => 0 :: 1 :: altEven r

private lemma alt0_ne_nil (r : ℕ) : alt0 r ≠ [] := by
  cases r <;> simp [alt0]

private lemma altEven_ne_nil (r : ℕ) : altEven r ≠ [] := by
  cases r <;> simp [altEven]

private lemma alt0_lt (r : ℕ) : ∀ d ∈ alt0 r, d < 10 := by
  induction r with
  | zero => simp [alt0]
  | succ r ih =>
    intro d hd
    simp only [alt0, List.mem_cons] at hd
    rcases hd with rfl | rfl | hd <;> [norm_num; norm_num; exact ih d hd]

private lemma altEven_lt (r : ℕ) : ∀ d ∈ altEven r, d < 10 := by
  induction r with
  | zero =>
    intro d hd
    simp only [altEven, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> norm_num
  | succ r ih =>
    intro d hd
    simp only [altEven, List.mem_cons] at hd
    rcases hd with rfl | rfl | hd <;> [norm_num; norm_num; exact ih d hd]

private lemma alt0_getLast (r : ℕ) : (alt0 r).getLast (alt0_ne_nil r) = 1 := by
  induction r with
  | zero => simp [alt0]
  | succ r ih =>
    simp only [alt0]
    rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons (alt0_ne_nil r)]
    exact ih

private lemma altEven_getLast (r : ℕ) : (altEven r).getLast (altEven_ne_nil r) = 1 := by
  induction r with
  | zero => simp [altEven]
  | succ r ih =>
    simp only [altEven]
    rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons (altEven_ne_nil r)]
    exact ih

private lemma alt0_length (r : ℕ) : r < (alt0 r).length := by
  induction r with
  | zero => simp [alt0]
  | succ r ih => simp [alt0]; omega

private lemma altEven_length (r : ℕ) : r < (altEven r).length := by
  induction r with
  | zero => simp [altEven]
  | succ r ih => simp [altEven]; omega

private lemma foldl_replicate_two (a : ℕ) :
    (List.replicate a 2).foldl (fun state digit => state.bind (consume · digit)) (some a) =
      some 0 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.replicate_succ, List.foldl_cons]
    have hc : consume (a + 1) 2 = some a := by
      unfold consume
      simp [show Even 2 by decide]
    simp [hc, ih]

private lemma foldl_alt0 (r : ℕ) :
    (alt0 r).reverse.foldl (fun state digit => state.bind (consume · digit)) (some 0) = some 1 := by
  induction r with
  | zero => simp [alt0, consume]
  | succ r ih =>
    simp only [alt0, List.reverse_cons, List.append_assoc, List.foldl_append, ih]
    simp [consume]

private lemma foldl_altEven (r : ℕ) :
    (altEven r).reverse.foldl (fun state digit => state.bind (consume · digit)) (some 0) =
      some 0 := by
  induction r with
  | zero => simp [altEven, consume]
  | succ r ih =>
    simp only [altEven, List.reverse_cons, List.append_assoc, List.foldl_append, ih]
    simp [consume]

private lemma ofDigits_ge_length :
    ∀ (l : List ℕ) (hne : l ≠ []), (∀ d ∈ l, d < 10) →
      l.getLast hne ≠ 0 → l.length ≤ Nat.ofDigits 10 l
  | [], h, _, _ => absurd rfl h
  | [d], _, _, hlast => by
    simp only [List.getLast_singleton] at hlast
    rw [Nat.ofDigits_singleton]
    simp only [List.length_singleton]
    omega
  | d :: a :: t, _, hlt, hlast => by
    have hne : a :: t ≠ [] := List.cons_ne_nil _ _
    have hlt' : ∀ x ∈ a :: t, x < 10 := fun x hx => hlt x (by simp [hx])
    have hlast' : (a :: t).getLast hne ≠ 0 := by simpa using hlast
    have ih := ofDigits_ge_length (a :: t) hne hlt' hlast'
    rw [Nat.ofDigits_cons]
    simp only [List.length_cons] at ih ⊢
    omega

private lemma ofDigits_mod_two (d : ℕ) (t : List ℕ) :
    Nat.ofDigits 10 (d :: t) % 2 = d % 2 := by
  rw [Nat.ofDigits_cons]
  omega

private lemma nonempty_step (used : Finset ℕ) (et ed : ℕ) :
    ∃ k : ℕ, 0 < k ∧ k ∉ used ∧
      (consume et k).isSome = true ∧ (consumeDigits ed k).isSome = true := by
  let r := used.sup id + 1
  let base := if et = 0 then alt0 r else altEven r
  let ds := base ++ List.replicate ed 2
  have hbase_ne : base ≠ [] := by
    dsimp [base]
    split_ifs <;> [exact alt0_ne_nil r; exact altEven_ne_nil r]
  have hds_ne : ds ≠ [] := List.append_ne_nil_of_left_ne_nil hbase_ne _
  have hbase_lt : ∀ d ∈ base, d < 10 := by
    dsimp [base]
    split_ifs <;> [exact alt0_lt r; exact altEven_lt r]
  have hds_lt : ∀ d ∈ ds, d < 10 := by
    intro d hd
    simp only [ds, List.mem_append, List.mem_replicate] at hd
    rcases hd with h | ⟨_, rfl⟩
    · exact hbase_lt d h
    · norm_num
  have hds_last : ds.getLast hds_ne ≠ 0 := by
    by_cases hed : ed = 0
    · have hds_eq : ds = base := by simp [ds, hed]
      have hbl : base.getLast hbase_ne ≠ 0 := by
        dsimp [base]
        split_ifs
        · rw [alt0_getLast]; decide
        · rw [altEven_getLast]; decide
      intro h0
      apply hbl
      rw [← h0]
      simp [ds, hed]
    · obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hed
      have hrep_ne : List.replicate (e + 1) 2 ≠ [] := by simp
      rw [show ds.getLast hds_ne = (List.replicate (e + 1) 2).getLast hrep_ne from
        List.getLast_append_of_ne_nil hds_ne hrep_ne]
      simp
  let k := Nat.ofDigits 10 ds
  have hlen : r < ds.length := by
    have hb : r < base.length := by
      dsimp [base]
      split_ifs <;> [exact alt0_length r; exact altEven_length r]
    simp [ds]
    omega
  have hk_ge : r < k := lt_of_lt_of_le hlen (ofDigits_ge_length ds hds_ne hds_lt hds_last)
  have hk_pos : 0 < k := by omega
  have hk_not_mem : k ∉ used := by
    intro hmem
    have hle := Finset.le_sup (f := id) hmem
    simp only [id_eq] at hle
    omega
  have hdig : Nat.digits 10 k = ds := by
    apply Nat.digits_ofDigits 10 (by norm_num) ds hds_lt
    intro h
    exact hds_last
  have hcd : (consumeDigits ed k).isSome = true := by
    unfold consumeDigits
    rw [hdig]
    dsimp [ds]
    rw [List.reverse_append, List.reverse_replicate, List.foldl_append, foldl_replicate_two]
    dsimp [base]
    split_ifs
    · rw [foldl_alt0]; rfl
    · rw [foldl_altEven]; rfl
  have hct : (consume et k).isSome = true := by
    unfold consume
    by_cases het : et = 0
    · simp only [het, ↓reduceIte]
      have hhead : ∃ t, ds = 1 :: t := by
        cases hr : r with
        | zero => exact ⟨List.replicate ed 2, by simp [ds, base, het, hr, alt0]⟩
        | succ r' => exact ⟨0 :: alt0 r' ++ List.replicate ed 2, by simp [ds, base, het, hr, alt0]⟩
      rcases hhead with ⟨t, ht⟩
      have hmod : k % 2 = 1 := by
        change Nat.ofDigits 10 ds % 2 = 1
        rw [ht, ofDigits_mod_two]
      rw [if_pos (Nat.odd_iff.mpr hmod)]
      rfl
    · simp only [het, ↓reduceIte]
      have hhead : ∃ rest, ds = 0 :: rest := by
        cases hr : r with
        | zero => exact ⟨1 :: List.replicate ed 2, by simp [ds, base, het, hr, altEven]⟩
        | succ r' => exact ⟨1 :: altEven r' ++ List.replicate ed 2, by simp [ds, base, het, hr, altEven]⟩
      rcases hhead with ⟨rest, hrest⟩
      have hmod : k % 2 = 0 := by
        change Nat.ofDigits 10 ds % 2 = 0
        rw [hrest, ofDigits_mod_two]
      rw [if_pos (Nat.even_iff.mpr hmod)]
      rfl
  exact ⟨k, hk_pos, hk_not_mem, hct, hcd⟩

private lemma greedyState_inv (n : ℕ) :
    (greedyState n).evenDigitsDue ≤ 9 ∧
    ((greedyState n).evenTermsDue = 0 → (greedyState n).evenDigitsDue ≤ 8) ∧
    2000000001 ∉ (greedyState n).used := by
  induction n with
  | zero =>
    refine ⟨by simp [greedyState], by simp [greedyState], by simp [greedyState]⟩
  | succ n ih =>
    rcases ih with ⟨hed9, h08, hnot⟩
    let cur := greedyState n
    let S : Set ℕ := {k : ℕ | 0 < k ∧ k ∉ cur.used ∧
      (consume cur.evenTermsDue k).isSome = true ∧
      (consumeDigits cur.evenDigitsDue k).isSome = true}
    have hne : S.Nonempty := nonempty_step cur.used cur.evenTermsDue cur.evenDigitsDue
    have hmem : sInf S ∈ S := Nat.sInf_mem hne
    rcases hmem with ⟨hk_pos, _, hct, hcd⟩
    have hnot_next : sInf S ≠ 2000000001 := by
      intro heq
      rw [heq] at hct hcd
      have het0 : cur.evenTermsDue = 0 := by
        unfold consume at hct
        split_ifs at hct with h0 _ heven
        · exact h0
        · simp at hct
        · exfalso; exact (by decide : ¬ Even 2000000001) heven
        · simp at hct
      have hed_le8 : cur.evenDigitsDue ≤ 8 := h08 het0
      have hed9' : cur.evenDigitsDue = 9 := by
        have : ∀ d ≤ 9, (consumeDigits d 2000000001).isSome = true → d = 9 := by
          intro d hd
          interval_cases d <;> decide
        exact this cur.evenDigitsDue hed9 hcd
      omega
    have hmem_used : 2000000001 ∉ (greedyState (n + 1)).used := by
      simp only [greedyState, Finset.mem_insert]
      rintro (heq | hmem')
      · exact hnot_next heq.symm
      · exact hnot hmem'
    cases hcd_eq : consumeDigits cur.evenDigitsDue (sInf S) with
    | none =>
      rw [hcd_eq] at hcd
      simp at hcd
    | some nd =>
      have hnd9 : nd ≤ 9 := by
        unfold consumeDigits at hcd_eq
        refine foldl_consume_le_nine (Nat.digits 10 (sInf S)).reverse hed9 ?_ hcd_eq
        intro d hd
        exact Nat.digits_lt_base (by norm_num) (List.mem_reverse.mp hd)
      cases het : cur.evenTermsDue with
      | zero =>
        have hodd : Odd (sInf S) := by
          unfold consume at hct
          rw [het] at hct
          simp only [↓reduceIte] at hct
          split_ifs at hct with ho
          · exact ho
          · simp at hct
        have hct_eq : consume cur.evenTermsDue (sInf S) = some (sInf S) := by
          unfold consume
          rw [het]
          simp [hodd]
        have hne0 : (greedyState (n + 1)).evenTermsDue ≠ 0 := by
          simp only [greedyState]
          change (consume cur.evenTermsDue (sInf S)).getD 0 ≠ 0
          rw [hct_eq]
          simp only [Option.getD_some]
          exact hk_pos.ne'
        have hed_eq : (greedyState (n + 1)).evenDigitsDue = nd := by
          simp only [greedyState]
          change (consumeDigits cur.evenDigitsDue (sInf S)).getD 0 = nd
          rw [hcd_eq]
          rfl
        refine ⟨?_, ?_, hmem_used⟩
        · rw [hed_eq]; exact hnd9
        · intro h0; exact absurd h0 hne0
      | succ t =>
        have heven : Even (sInf S) := by
          unfold consume at hct
          rw [het] at hct
          simp only [Nat.succ_ne_zero, ↓reduceIte] at hct
          split_ifs at hct with he
          · exact he
          · simp at hct
        have hdig : Nat.digits 10 (sInf S) = (sInf S % 10) :: Nat.digits 10 (sInf S / 10) :=
          Nat.digits_def' (by norm_num) hk_pos
        have hnd8 : nd ≤ 8 := by
          unfold consumeDigits at hcd_eq
          rw [hdig, List.reverse_cons] at hcd_eq
          refine foldl_consume_even_last (Nat.digits 10 (sInf S / 10)).reverse hed9 ?_ ?_ hcd_eq
          · intro d hd
            exact Nat.digits_lt_base (by norm_num) (List.mem_reverse.mp hd)
          · rw [Nat.even_iff] at heven ⊢
            omega
        have hed_eq : (greedyState (n + 1)).evenDigitsDue = nd := by
          simp only [greedyState]
          change (consumeDigits cur.evenDigitsDue (sInf S)).getD 0 = nd
          rw [hcd_eq]
          rfl
        refine ⟨?_, ?_, hmem_used⟩
        · rw [hed_eq]; omega
        · intro _; rw [hed_eq]; exact hnd8

end OEISA277623Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a277623.main) := by
  intro h
  have hodd : Odd 2000000001 := by decide
  have hex : ∃ need : ℕ, need ≤ 9 ∧ (OMA.S_oeis_a277623.consumeDigits need 2000000001).isSome = true :=
    ⟨9, by norm_num, by decide⟩
  rcases h 2000000001 hodd hex with ⟨n, hn⟩
  exact (OEISA277623Proof.greedyState_inv n).2.2 hn
