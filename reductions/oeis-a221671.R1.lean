import OMAStatements.S_oeis_a221671

namespace OMA.R_oeis_a221671_R1
open OMA.S_oeis_a221671

/-- Only the even-valued plateau endpoints, starting at n=7. -/
def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ i d : ℤ, 0 < d →
    numSq (m*(3*m+1)/2) i d ≤ 2*m

/-- Only the odd-valued plateau endpoints after the exceptional n=5. -/
def H2 : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∀ i d : ℤ, 0 < d →
    numSq (m*(3*m-1)/2) i d ≤ 2*m-1

/-- The classical no-four-squares-in-AP theorem, in count form. -/
def H3 : Prop :=
  ∀ i d : ℤ, 0 < d → numSq 4 i d ≤ 3

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a221671.main := by
  intro h1 h2 h3
  let P (m : ℕ) := (List.range m).flatMap fun j => row (j+1)
  let S (m : ℕ) := m*(3*m+1)/2
  let B (m : ℕ) := m*(3*m-1)/2

  have P_succ (m : ℕ) : P (m+1) = P m ++ row (m+1) := by
    simp [P, List.range_succ, List.flatMap_append]

  have P_double (m : ℕ) : 2*(P m).length = m*(3*m+1) := by
      induction m with
      | zero => simp [P]
      | succ m ih =>
        rw [P_succ]
        simp [row]
        have h1 : 2 * (m+1) - 1 = 2*m+1 := by omega
        rw [h1]
        nlinarith

  have S_len (m : ℕ) : (P m).length = S m := by
    have h := P_double m
    unfold S
    omega

  have S_double (j : ℕ) : 2*S j=j*(3*j+1) := by
    simpa [S_len] using P_double j

  have B_len (m : ℕ) : B (m+1) = S m + (2*(m+1)-1) := by
    have h := S_len m
    have h' : (m+1)*(3*(m+1)-1) = m*(3*m+1)+2*(2*(m+1)-1) := by
      have : 3*(m+1)-1=3*m+2 := by omega
      rw [this]
      have : 2*(m+1)-1=2*m+1 := by omega
      rw [this]
      ring
    unfold B S
    omega

  have S_succ (m : ℕ) : S (m+1) = B (m+1)+(m+1) := by
    rw [←S_len, P_succ, B_len, ←S_len]
    simp [row, Nat.add_assoc]

  have S_ge (m : ℕ) : m ≤ S m := by
    induction m with
    | zero => simp [S]
    | succ m ih => rw [S_succ, B_len]; omega

  have S_strict : StrictMono S := by
    apply strictMono_nat_of_lt_succ
    intro k
    rw [S_succ, B_len]
    omega

  have P_get (m n k : ℕ) (hm : m≤n) (hk : k<(P m).length) :
      (P n).getD k 0 = (P m).getD k 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    clear hm
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.add_succ, P_succ, List.getD_append, ih]
      rw [S_len]
      rw [S_len] at hk
      have h : S m ≤ S (m+j) := S_strict.monotone (by omega)
      omega

  have plateau (n : ℕ) (hn : n≥1) :
      ∃ m : ℕ, S m < n ∧
        ((n ≤ B (m+1) ∧ A193832 n = 2*(m+1)-1) ∨
         (B (m+1) < n ∧ n ≤ S (m+1) ∧ A193832 n = 2*(m+1))) := by
    have hex : ∃ j, n≤S j := ⟨n, S_ge n⟩
    let j := Nat.find hex
    have hj : n≤S j := Nat.find_spec hex
    have hjn : j≤n := Nat.find_min' hex (S_ge n)
    have hj0 : j≠0 := by
      intro e
      rw [e] at hj
      simp [S] at hj
      omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    have hmj : j=m+1 := hm
    rw [hmj] at hj hjn
    have hmS : S m<n := by
      by_contra! hc
      have h := Nat.find_min' hex hc
      change (j ≤ m) at h
      omega
    refine ⟨m, hmS, ?_⟩
    have hg : A193832 n = (P (m+1)).getD (n-1) 0 := by
      unfold A193832
      change (P n).getD (n-1) 0 = _
      apply P_get
      · omega
      · rw [S_len]; omega
    rw [P_succ, List.getD_append_right] at hg
    · rw [S_len] at hg
      rw [row] at hg
      by_cases hb : n ≤ B (m+1)
      · left
        refine ⟨hb, ?_⟩
        rw [List.getD_append, List.getD_replicate] at hg
        · exact hg
        · rw [B_len] at hb; omega
        · simp; rw [B_len] at hb; omega
      · right
        refine ⟨by omega, by omega, ?_⟩
        rw [List.getD_append_right, List.length_replicate, List.getD_replicate] at hg
        · exact hg
        · have hc : n≤S (m+1) := by omega
          rw [S_succ, B_len] at hc
          omega
        · simp; rw [B_len] at hb; omega
    · rw [S_len]; omega
  have sq_mono (n N : ℕ) (i d : ℤ) (hn : n≤N) : numSq n i d ≤ numSq N i d := by
    apply Set.ncard_le_ncard
    · intro t ht
      exact ⟨lt_of_lt_of_le ht.1 hn, ht.2⟩
    · exact (Set.finite_Iio N).subset (fun _ ht => ht.1)
  have sq_bound (n : ℕ) (i d : ℤ) : numSq n i d ≤ n := by
    have h : numSq n i d ≤ (Set.Iio n).ncard := Set.ncard_le_ncard (fun _ h => h.1) (Set.finite_Iio n)
    simpa using h
  have S_square (j : ℕ) : IsSquare (1+(S j : ℤ)*24) := by
    have h := S_double j
    have hz : (2:ℤ) * (S j : ℤ) = (j : ℤ)*(3*(j : ℤ)+1) := by exact_mod_cast h
    refine ⟨6*(j : ℤ)+1, ?_⟩
    nlinarith
  have B_square (j : ℕ) : IsSquare (1+(B (j+1) : ℤ)*24) := by
    have h := B_len j
    have h₂ : (B (j+1) : ℤ) = (S j : ℤ) + (2*(j:ℤ)+1) := by
      have h' : B (j+1)=S j+(2*j+1) := by omega
      exact_mod_cast h'
    have hS := S_double j
    have hz : (2:ℤ) * (S j : ℤ) = (j : ℤ)*(3*(j : ℤ)+1) := by exact_mod_cast hS
    refine ⟨6*(j:ℤ)+5, ?_⟩
    nlinarith

  have lower (m n l : ℕ) (hm : S m < n) (hl : l ≤ m+1) 
      (hb : ∀ j : ℕ, j < l → B (j+1) < n) : m+1+l ≤ numSq n 1 24 := by
    let X := (Finset.range (m+1)).image S
    let Y := (Finset.range l).image (fun j => B (j+1))
    have B_between (j : ℕ) : S j < B (j+1) ∧ B (j+1) < S (j+1) := by
      rw [B_len, S_succ, B_len]
      constructor <;> omega
    have B_strict : StrictMono (fun j => B (j+1)) := by
      intro i j hij
      have h := S_strict.monotone (show i+1 ≤ j by omega)
      exact lt_trans (lt_of_lt_of_le (B_between i).2 h) (B_between j).1
    have hd : Disjoint X Y := by
      rw [Finset.disjoint_left]
      intro t htX htY
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp htX
      obtain ⟨j, hj, he⟩ := Finset.mem_image.mp htY
      by_cases hij : i≤j
      · have h := S_strict.monotone hij
        have hh := (B_between j).1
        omega
      · have h := S_strict.monotone (show j+1 ≤ i by omega)
        have hh := (B_between j).2
        omega
    have hc : (X∪Y).card = m+1+l := by
      rw [Finset.card_union_of_disjoint hd]
      simp [X, Y, Finset.card_image_of_injective, S_strict.injective, B_strict.injective]
    have hsub : (↑(X∪Y) : Set ℕ) ⊆ {t : ℕ | t<n ∧ IsSquare (1+(t:ℤ)*24)} := by
      intro t ht
      rcases Finset.mem_union.mp (Finset.mem_coe.mp ht) with h | h
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
        have hh := S_strict.monotone (show j ≤ m by simpa using hj)
        exact ⟨lt_of_le_of_lt hh hm, S_square j⟩
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
        exact ⟨hb j (Finset.mem_range.mp hj), B_square j⟩
    have h := Set.ncard_le_ncard hsub ((Set.finite_Iio n).subset (fun _ h => h.1))
    rw [Set.ncard_coe_finset, hc] at h
    exact h

  intro n hn hne
  obtain ⟨m, hm, hp | hp⟩ := plateau n hn
  all_goals
    have hl : A193832 n ≤ numSq n 1 24 := by
      first
      | rw [hp.2]
        have h := lower m n m hm (by omega) (by
          intro j hj
          have h' : B (j+1) < S (j+1) := by rw [S_succ]; omega
          have hj' := S_strict.monotone (show j+1 ≤ m by omega)
          omega)
        omega
      | rw [hp.2.2]
        have h := lower m n (m+1) hm (by omega) (by
          intro j hj
          by_cases hjm : j = m
          · simpa [hjm] using hp.1
          · have h' : B (j+1) < S (j+1) := by rw [S_succ]; omega
            have hj' := S_strict.monotone (show j+1 ≤ m by omega)
            omega)
        omega
    have hbelow : A193832 n ≤ a n := by
      apply le_trans hl
      unfold a
      apply le_csSup
      · refine ⟨n, ?_⟩
        rintro c ⟨i,d,hd,rfl⟩
        exact sq_bound n i d
      · exact ⟨1,24,by norm_num,rfl⟩
    apply le_antisymm _ hbelow
    unfold a
    apply csSup_le
    · exact ⟨numSq n 1 24, 1,24,by norm_num,rfl⟩
    rintro c ⟨i,d,hd,rfl⟩
    by_cases hsmall : n ≤ 4
    · interval_cases n
      · exact (sq_bound 1 i d).trans (show 1 ≤ A193832 1 by decide)
      · exact (sq_bound 2 i d).trans (show 2 ≤ A193832 2 by decide)
      · exact (sq_bound 3 i d).trans (show 3 ≤ A193832 3 by decide)
      · exact (h3 i d hd).trans (show 3 ≤ A193832 4 by decide)
  · have hm2 : 3 ≤ m+1 := by
      by_contra! hc
      have : m < 2 := by omega
      interval_cases m <;> norm_num [B, S] at hp <;> omega
    rw [hp.2]
    exact (sq_mono n (B (m+1)) i d hp.1).trans (h2 (m+1) hm2 i d hd)
  · have hm2 : 2 ≤ m+1 := by
      by_contra! hc
      have : m < 1 := by omega
      interval_cases m <;> norm_num [B, S] at hp <;> omega
    rw [hp.2.2]
    exact (sq_mono n (S (m+1)) i d hp.2.1).trans (h1 (m+1) hm2 i d hd)

end OMA.R_oeis_a221671_R1
