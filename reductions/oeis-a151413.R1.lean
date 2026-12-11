import OMAStatements.S_oeis_a151413

/-!
# A151413: local obstructions in the greedy sequence
The base window includes the first occurrences of 13 and 17. Beyond it a
prime can jump over an unseen smaller prime only if the gcd-reduced
lagged term equals the new prime itself. No permutation hypothesis or
assumption that any further primes occur is needed.
-/

namespace OMA.R_oeis_a151413_R1
open OMA.S_oeis_a151413

def H1 : Prop := ∀ k < 1063, ∀ p q : ℕ,
    (reversedPrefix (k+1)).getD 0 0 = p → p.Prime → q.Prime → q < p →
    q ∈ reversedPrefix k

def H2 : Prop := ∀ k ≥ 1063, ∀ p q : ℕ,
    let l := reversedPrefix k
    p.Prime → q.Prime → q < p → p ∉ l →
      l.getD 1 0 / Nat.gcd (l.getD 1 0) (l.getD 0 0) = p → q ∈ l

lemma prefix_len (k : ℕ) : (reversedPrefix k).length = k+2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [reversedPrefix, ih]

private theorem admissible (l : List ℕ) (hx : 0 < l.getD 1 0) :
    {m : ℕ | 0 < m ∧ m ∉ l ∧ l.getD 1 0 ∣ m * l.getD 0 0}.Nonempty := by
  let x := l.getD 1 0
  let w := x*(l.sum+1)
  have h : l.sum < w := by
    dsimp [w]; nlinarith only [hx, Nat.mul_le_mul_right (l.sum+1) (show 1 ≤ x from hx)]
  exact ⟨w, by omega, fun hm => (Nat.not_le_of_gt h) (List.le_sum_of_mem hm),
    dvd_mul_of_dvd_left (dvd_mul_right x _) _⟩

private theorem prefix_facts (k : ℕ) :
    (∀ a ∈ reversedPrefix k, 0 < a) ∧ (reversedPrefix k).Nodup := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h1 : 1 < (reversedPrefix k).length := by rw [prefix_len]; omega
    have hx : 0 < (reversedPrefix k).getD 1 0 := by
      rw [List.getD_eq_getElem _ _ h1]
      exact ih.1 _ (List.getElem_mem _)
    obtain ⟨hp, hm, _⟩ := Nat.sInf_mem (admissible _ hx)
    exact ⟨by simpa only [reversedPrefix,List.mem_cons,forall_eq_or_imp] using
      And.intro hp ih.1, List.nodup_cons.mpr ⟨hm,ih.2⟩⟩

private theorem increasing_prefix {k j : ℕ} (h : k ≤ j) :
    (reversedPrefix k).reverse <+: (reversedPrefix j).reverse := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ j _ ih =>
    apply ih.trans
    simp only [reversedPrefix, List.reverse_cons]
    exact List.prefix_append _ _

private theorem term_at {i k : ℕ} (hi : 0 < i) (hk : i ≤ k+2) :
    term i = (reversedPrefix k).reverse[i-1]'(by simp [prefix_len]; omega) := by
  unfold term
  rw [List.getD_eq_getElem _ _ (by simp [prefix_len]; omega)]
  rcases le_total i k with h|h
  · exact (increasing_prefix h).getElem _
  · exact ((increasing_prefix h).getElem _).symm

private theorem injective_pos {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (eq : term i = term j) : i = j := by
  rw [term_at (k:=i+j) hi (by omega), term_at (k:=i+j) hj (by omega)] at eq
  have h := (List.nodup_reverse.mpr (prefix_facts (i+j)).2).getElem_inj_iff.mp eq
  omega

private theorem mem_before (k a : ℕ) :
    a ∈ reversedPrefix k ↔ ∃ i, 0 < i ∧ i ≤ k+2 ∧ term i = a := by
  rw [← List.mem_reverse, List.mem_iff_getElem]
  constructor
  · rintro ⟨j,hj,ha⟩
    have h : j < k+2 := by simpa [prefix_len] using hj
    refine ⟨j+1, by omega, by omega, ?_⟩
    simpa only [term_at (k:=k) (i:=j+1) (by omega) (by omega), Nat.add_sub_cancel] using ha
  · rintro ⟨i,hi,hk,ha⟩
    exact ⟨i-1, by simp [prefix_len]; omega, (term_at hi hk).symm.trans ha⟩

private theorem term_new (k : ℕ) :
    term (k+3) = (reversedPrefix (k+1)).getD 0 0 := by
  rw [term_at (k:=k+1) (by omega) (by omega)]
  simp only [reversedPrefix,List.reverse_cons,List.getD_cons_zero]
  rw [List.getElem_append_right (by simp [prefix_len])]
  simp [prefix_len]

private theorem local_order (h₁ : H1) (h₂ : H2) {i q : ℕ} (hi : 0 < i)
    (hp : (term i).Prime) (hq : q.Prime) (hlt : q < term i) :
    ∃ j, 0 < j ∧ j < i ∧ term j = q := by
  have qi := hq.two_le
  have h3 : 3 ≤ i := by
    by_contra! h
    interval_cases i
    · have : term 1 = 1 := term_at (k:=0) (by decide) (by decide)
      omega
    · have : term 2 = 2 := term_at (k:=0) (by decide) (by decide)
      omega
  obtain ⟨k,rfl⟩ : ∃ k, i=k+3 := ⟨i-3, by omega⟩
  let l := reversedPrefix k
  let p := term (k+3)
  have ep : (reversedPrefix (k+1)).getD 0 0 = p := (term_new k).symm
  have hx : 0 < l.getD 1 0 := by
    rw [List.getD_eq_getElem _ _ (by simp [l,prefix_len])]
    exact (prefix_facts k).1 _ (List.getElem_mem _)
  have hm := Nat.sInf_mem (admissible l hx)
  have eq : sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ l.getD 1 0 ∣ m*l.getD 0 0} = p := ep
  rw [eq] at hm
  obtain ⟨_, unseen, dv⟩ := hm
  have criterion (m : ℕ) :
      l.getD 1 0 / Nat.gcd (l.getD 1 0) (l.getD 0 0) ∣ m ↔
        l.getD 1 0 ∣ m*l.getD 0 0 := by
    rw [Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_pos_of_pos_left _ hx),
      Nat.dvd_gcd_mul_iff_dvd_mul, Nat.mul_comm]
  have found : q ∈ l := by
    by_cases small : k < 1063
    · exact h₁ k small p q ep hp hq hlt
    · rcases hp.eq_one_or_self_of_dvd _ ((criterion p).mpr dv) with one|same
      · by_contra miss
        have pass : l.getD 1 0 ∣ q*l.getD 0 0 := (criterion q).mp (by rw [one]; exact one_dvd _)
        have le := Nat.sInf_le (s:={m : ℕ | 0 < m ∧ m ∉ l ∧ l.getD 1 0 ∣ m*l.getD 0 0})
          (m:=q) ⟨hq.pos,miss,pass⟩
        rw [eq] at le
        exact (Nat.not_le_of_gt hlt) le
      · exact h₂ k (by omega) p q hp hq hlt unseen same
  obtain ⟨j,hj,hk,he⟩ := (mem_before k q).mp found
  exact ⟨j,hj,by omega,he⟩

private theorem rank_of_prime (h₁ : H1) (h₂ : H2) {i : ℕ} (hi : 0 < i)
    (hp : (term i).Prime) :
    ((Finset.Ico 1 i).filter (fun j => (term j).Prime)).card = Nat.count Nat.Prime (term i) := by
  rw [Nat.count_eq_card_filter_range]
  apply Finset.card_bij (fun j _ => term j)
  · intro j hj
    obtain ⟨m,hjp⟩ := Finset.mem_filter.mp hj
    obtain ⟨jpos,jlt⟩ := Finset.mem_Ico.mp m
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,hjp⟩
    rcases lt_trichotomy (term j) (term i) with a|a|a
    · exact a
    · have h := injective_pos jpos hi a
      omega
    · obtain ⟨t,ht,htj,he⟩ := local_order h₁ h₂ jpos hjp hp a
      have h := injective_pos ht hi he
      omega
  · intro i1 hi1 i2 hi2 he
    exact injective_pos (Finset.mem_Ico.mp (Finset.mem_filter.mp hi1).1).1
      (Finset.mem_Ico.mp (Finset.mem_filter.mp hi2).1).1 he
  · intro q hq
    obtain ⟨r,prime⟩ := Finset.mem_filter.mp hq
    obtain ⟨j,hj,lt,he⟩ := local_order h₁ h₂ hi hp prime (Finset.mem_range.mp r)
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj,lt⟩,he ▸ prime⟩,he⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a151413.main := by
  classical
  intro h₁ h₂ n hn
  let p := Nat.nth Nat.Prime (n-1)
  have hp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have rank : Nat.count Nat.Prime p = n-1 :=
    Nat.count_nth (fun hf => (Nat.infinite_setOfPred_prime hf).elim)
  have eq (i : ℕ) (hi : 0 < i) :
      (term i).Prime ∧ ((Finset.Ico 1 i).filter (fun j => (term j).Prime)).card = n-1
        ↔ term i = p := by
    constructor
    · rintro ⟨pr,card⟩
      rw [rank_of_prime h₁ h₂ hi pr] at card
      exact (Nat.nth_count pr).symm.trans (congrArg (Nat.nth Nat.Prime) card)
    · intro he
      have pr : (term i).Prime := he ▸ hp
      exact ⟨pr,(rank_of_prime h₁ h₂ hi pr).trans (he ▸ rank)⟩
  unfold primeEncounterIndex valueIndex firstIndex
  have ex : (∃ i, 0 < i ∧ (term i).Prime ∧
      ((Finset.Ico 1 i).filter (fun j => (term j).Prime)).card = n-1) ↔
      ∃ i, 0 < i ∧ term i = p := by
    exact exists_congr (fun i => and_congr_right (eq i))
  have sets : {i : ℕ | 0 < i ∧ (term i).Prime ∧
      ((Finset.Ico 1 i).filter (fun j => (term j).Prime)).card = n-1} =
      {i : ℕ | 0 < i ∧ term i = p} := by
    ext i; exact and_congr_right (eq i)
  dsimp only
  rw [propext ex, sets]

end OMA.R_oeis_a151413_R1
