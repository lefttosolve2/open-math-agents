import OMAReductions.R_oeis_a330077_R1

open OMA.S_oeis_a330077

namespace DivisorBound

private def small (n : ℕ) : List ℕ :=
  (List.range' 1 141).filter (fun d => n % d == 0 && d * d ≤ n)

private def factors (n : ℕ) : List ℕ :=
  let s := small n
  s ++ ((s.filter (fun d => d * d < n)).map (n / ·)).reverse

private theorem mem_small (n d : ℕ) :
    d ∈ small n ↔ 0 < d ∧ d ≤ 141 ∧ d ∣ n ∧ d * d ≤ n := by
  simp [small, List.mem_range'_1, Nat.dvd_iff_mod_eq_zero]
  omega

private theorem square_bound {a : ℕ} (h : a * a ≤ 20000) : a ≤ 141 := by
  by_contra! ht
  have := Nat.mul_le_mul ht ht
  omega

private theorem factor_set {n : ℕ} (hn : 0 < n) (hb : n ≤ 20000) :
    (factors n).toFinset = n.divisors := by
  ext d
  simp only [List.mem_toFinset, factors, List.mem_append, List.mem_reverse, List.mem_map, List.mem_filter,
    decide_eq_true_eq, mem_small, Nat.mem_divisors]
  constructor
  · rintro (h | ⟨k, ⟨hk, _⟩, rfl⟩)
    · exact ⟨h.2.2.1, hn.ne'⟩
    · exact ⟨Nat.div_dvd_of_dvd hk.2.2.1, hn.ne'⟩
  · rintro ⟨hd, _⟩
    have hdpos := Nat.pos_of_dvd_of_pos hd hn
    obtain ⟨q, hq⟩ := hd
    have hqp : 0 < q := Nat.pos_of_mul_pos_left (hq ▸ hn)
    by_cases h : d ≤ q
    · have hsq : d * d ≤ n := hq ▸ Nat.mul_le_mul_left d h
      exact Or.inl ⟨hdpos, square_bound (hsq.trans hb), ⟨q, hq⟩, hsq⟩
    · have hsq : q * q < n := hq ▸ Nat.mul_lt_mul_of_pos_right (by omega) hqp
      exact Or.inr ⟨q, ⟨⟨hqp, square_bound (hsq.le.trans hb), ⟨d, hq.trans (Nat.mul_comm ..)⟩,
        hsq.le⟩, hsq⟩, Nat.div_eq_of_eq_mul_left hqp hq⟩

private def weight (a b : ℕ) : ℕ :=
  if a < b then 4095 / (b - a) + 1 else 0

private theorem term_bound (a b : ℕ) :
    (if a < b then 1 / ((b : ℚ) - a) else 0) * 4096 ≤ weight a b := by
  unfold weight
  split_ifs with h
  · have hab : 0 < b - a := by omega
    have hg := Nat.lt_mul_div_succ 4095 hab
    have hcast : (4096 : ℚ) ≤ ((b - a : ℕ) : ℚ) * ((4095 / (b - a) + 1 : ℕ) : ℚ) := by
      exact_mod_cast (show 4096 ≤ (b-a) * (4095/(b-a)+1) from hg)
    rw [Nat.cast_sub h.le] at hcast
    have hpos : (0 : ℚ) < (b : ℚ) - a := sub_pos.mpr (by exact_mod_cast h)
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hpos]
    simpa [mul_comm] using hcast
  · simp

private def row (a : ℕ) : List ℕ → ℕ
  | [] => 0
  | b :: t => weight a b + row a t

private def total (s : List ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: t => row a s + total s t

private theorem row_eq (a : ℕ) (s : List ℕ) : row a s = (s.map (weight a)).sum := by
  induction s <;> simp [row, *]

private theorem total_eq (s t : List ℕ) : total s t = (t.map (fun a => row a s)).sum := by
  induction t <;> simp [total, *]

private theorem bound_of_list {n : ℕ} {s : List ℕ} (hs : s.toFinset = n.divisors)
    (hd : s.Nodup) (hc : total s s < s.length * 4096) : H n < n.divisors.card := by
  have hrow (a : ℕ) : ∑ b ∈ s.toFinset, weight a b = row a s := by
    rw [List.sum_toFinset _ hd, row_eq]
  have htot : (∑ a ∈ s.toFinset, ∑ b ∈ s.toFinset, weight a b) = total s s := by
    simp_rw [hrow]
    rw [List.sum_toFinset _ hd, total_eq]
  have h : H n * 4096 ≤ (total s s : ℚ) := by
    rw [H, ← hs, Finset.sum_filter, Finset.sum_product, Finset.sum_mul, ← htot]
    push_cast
    exact Finset.sum_le_sum fun a _ => by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun b _ => term_bound a b
  rw [← hs, List.toFinset_card_of_nodup hd]
  have hc' : (total s s : ℚ) < s.length * 4096 := by exact_mod_cast hc
  linarith

private def upperRow (a : ℕ) : List ℕ → ℕ
  | [] => 0
  | b :: t => (4095 / (b - a) + 1) + upperRow a t

private def triangle : List ℕ → ℕ
  | [] => 0
  | a :: t => upperRow a t + triangle t

private def increasing : List ℕ → Bool
  | a :: b :: t => a < b && increasing (b :: t)
  | _ => true

private theorem sorted_of_increasing : ∀ {s : List ℕ},
    increasing s = true → s.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => by simp
  | a :: b :: t, h => by
    have ⟨hab, ht⟩ : a < b ∧ increasing (b :: t) = true := by simpa [increasing] using h
    have hs := sorted_of_increasing ht
    refine .cons (fun x hx => ?_) hs
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact hab
    · exact hab.trans (List.pairwise_cons.mp hs |>.1 x hxt)

private theorem upperRow_eq {a : ℕ} {t : List ℕ} (h : ∀ b ∈ t, a < b) :
    upperRow a t = row a t := by
  induction t with
  | nil => rfl
  | cons b t ih =>
    simp only [upperRow, row, weight, if_pos (h b (by simp))]
    rw [ih (fun c hc => h c (by simp [hc]))]

private theorem total_cons (s t : List ℕ) (a : ℕ) (h : ∀ b ∈ t, a ≤ b) :
    total (a :: s) t = total s t := by
  induction t with
  | nil => rfl
  | cons b t ih =>
    simp only [total, row, weight, if_neg (not_lt_of_ge (h b (by simp))), zero_add]
    rw [ih (fun c hc => h c (by simp [hc]))]

private theorem triangle_eq {s : List ℕ} (hs : s.Pairwise (· < ·)) :
    triangle s = total s s := by
  induction hs with
  | nil => rfl
  | @cons a t h _ ih =>
    simp only [triangle, total, row, weight, lt_irrefl, if_false, zero_add]
    rw [upperRow_eq h, ih, total_cons _ _ _ (fun b hb => (h b hb).le)]

private def check (n : ℕ) : Bool :=
  let s := factors n
  increasing s && decide (triangle s < s.length * 4096)

private theorem check_sound {n : ℕ} (hn : 0 < n) (hb : n ≤ 20000) (h : check n) :
    H n < n.divisors.card := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  have hs := sorted_of_increasing h.1
  exact bound_of_list (factor_set hn hb) hs.nodup ((triangle_eq hs) ▸ h.2)

private def covers (lo count : ℕ) : Prop :=
  ∀ n, lo ≤ n → n < lo + count → check n = true

private theorem of_block {lo count : ℕ} (h : (List.range' lo count).all check = true) :
    covers lo count := fun n h₁ h₂ =>
  List.all_eq_true.mp h n (List.mem_range'_1.mpr ⟨h₁, h₂⟩)

private theorem join {lo a b : ℕ} (l : covers lo a) (r : covers (lo + a) b) :
    covers lo (a + b) := by
  intro n h₁ h₂
  by_cases hn : n < lo + a
  · exact l n h₁ hn
  · exact r n (by omega) (by omega)


private theorem halve (lo count : ℕ)
    (left : covers lo (count / 2))
    (right : covers (lo + count / 2) (count - count / 2)) : covers lo count := by
  convert join left right using 1
  omega

set_option maxHeartbeats 12000000 in
private theorem finite_bound : covers 5041 14960 := by
  iterate 10 (all_goals apply halve)
  all_goals apply of_block
  all_goals decide +kernel

end DivisorBound

theorem OMA.solution : OMA.R_oeis_a330077_R1.H1 := by
  intro n hlo hhi
  apply DivisorBound.check_sound (by omega) hhi
  exact DivisorBound.finite_bound n hlo (by omega)
