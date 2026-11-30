import OMAReductions.R_oeis_a088618_R1

namespace A7A088618

open OMA.S_oeis_a088618 OMA.R_oeis_a088618_R1

lemma foldl_ge (rest : List ℕ) (v : ℕ) : v ≤ rest.foldl cat v := by
  induction rest generalizing v with
  | nil => simp
  | cons y rest ih =>
    simp only [List.foldl_cons]
    refine le_trans ?_ (ih _)
    unfold cat
    have : 1 ≤ 10 ^ (Nat.digits 10 y).length := Nat.one_le_pow _ _ (by norm_num)
    nlinarith

lemma catList_pos (l : List ℕ) (h : ∀ x ∈ l, 0 < x) (hne : l ≠ []) : 0 < catList l := by
  obtain ⟨x, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  unfold catList
  simp only [List.foldl_cons]
  refine lt_of_lt_of_le ?_ (foldl_ge rest _)
  unfold cat
  rw [zero_mul, zero_add]
  exact h x (by simp)

lemma terms_odd (k : ℕ) : ∀ x ∈ terms k, Odd x := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    intro x hx
    rw [terms, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact ih x hx
    · exact (chosen k).1

lemma terms_nodup (k : ℕ) : (terms k).Nodup := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    rw [terms, ← List.concat_eq_append]
    exact List.Nodup.concat (chosen k).2.1 ih

lemma five_mem (l : List ℕ) (hl : ∀ x ∈ l, Odd x) {m : ℕ} (ho : Odd m) (hd : 5 ∣ m)
    (hn : m ∉ l) : m ∈ cands l := by
  refine ⟨ho, hn, ?_⟩
  intro j hj prime
  rw [suffix_eq] at prime
  have hne : l.drop j ≠ [] := by
    intro h
    rw [List.drop_eq_nil_iff] at h
    omega
  have hv : 0 < catList (l.drop j) :=
    catList_pos _ (fun x hx => (hl x (List.mem_of_mem_drop hx)).pos) hne
  have h := prime.eq_one_or_self_of_dvd 5 (five_divides ho.pos hd _)
  unfold cat at h
  have : 0 < catList (l.drop j) * 10 ^ (Nat.digits 10 m).length :=
    Nat.mul_pos hv (by positivity)
  have hm5 : 5 ≤ m := Nat.le_of_dvd ho.pos hd
  omega

end A7A088618

open OMA.S_oeis_a088618 OMA.R_oeis_a088618_R1 in
theorem OMA.solution : OMA.R_oeis_a088618_R1.H1 := by
  refine ⟨fun k => always_next _, ?_, ?_⟩
  · intro k
    rw [last_choice]
    have hF : ((Finset.range (k + 1)).image (fun i => 10 * i + 5)).card = k + 1 := by
      rw [Finset.card_image_of_injective _ (fun a b h => by omega)]
      simp
    have hT : (terms k).toFinset.card < ((Finset.range (k + 1)).image (fun i => 10 * i + 5)).card := by
      rw [hF]
      have := List.toFinset_card_le (terms k)
      rw [size] at this
      omega
    obtain ⟨x, hxF, hxT⟩ := Finset.exists_mem_notMem_of_card_lt_card hT
    rw [List.mem_toFinset] at hxT
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxF
    rw [Finset.mem_range] at hi
    have hmem := A7A088618.five_mem (terms k) (A7A088618.terms_odd k) (m := 10 * i + 5)
      ⟨5 * i + 2, by omega⟩ ⟨2 * i + 1, by omega⟩ hxT
    have := Nat.sInf_le hmem
    omega
  · intro m ho hd
    have hK : m ∈ terms (m / 2 + 1) := by
      by_contra hno
      have hlt : ∀ k ≤ m / 2 + 1, ∀ x ∈ terms k, x < m := by
        intro k hk
        induction k with
        | zero => simp [terms]
        | succ k ih =>
          intro x hx
          rw [terms, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact ih (by omega) x hx
          · have hmk : m ∉ terms k := fun h => hno (persists (by omega) h)
            have hle := Nat.sInf_le (A7A088618.five_mem (terms k) (A7A088618.terms_odd k) ho hd hmk)
            have hne : sInf (cands (terms k)) ≠ m := by
              intro heq
              exact hno (persists hk (by rw [terms, heq]; simp))
            omega
      have hcard : (terms (m / 2 + 1)).toFinset.card ≤ (Finset.range (m / 2)).card := by
        apply Finset.card_le_card_of_injOn (fun x => x / 2)
        · intro x hx
          simp only [Finset.mem_coe, List.mem_toFinset, Finset.mem_range] at hx ⊢
          have h1 := hlt _ le_rfl x hx
          have h2 := Nat.odd_iff.mp (A7A088618.terms_odd _ x hx)
          have h3 := Nat.odd_iff.mp ho
          omega
        · intro x hx y hy hxy
          simp only [Finset.mem_coe, List.mem_toFinset] at hx hy hxy
          have h2 := Nat.odd_iff.mp (A7A088618.terms_odd _ x hx)
          have h3 := Nat.odd_iff.mp (A7A088618.terms_odd _ y hy)
          omega
      rw [List.toFinset_card_of_nodup (A7A088618.terms_nodup _), size, Finset.card_range] at hcard
      omega
    obtain ⟨n, hn, hnK, ha⟩ := appeared hK
    exact ⟨n, hn, hnK, ha⟩
