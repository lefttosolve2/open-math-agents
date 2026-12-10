import OMAStatements.S_oeis_a032594

-- Reduction oeis-a032594.R1 of A032594
-- Credit: @para1lel
-- An explicit palindrome separates distinct digit lengths or distinct outer digits.

namespace OMA.R_oeis_a032594_R1

open OMA.S_oeis_a032594

private theorem prime_odd_length {p : ℕ} (hlarge : 11 < p) (hp : p.Prime) (hpal : IsPal p) :
    Odd (Nat.digits 10 p).length := by
  rcases Nat.even_or_odd ((Nat.digits 10 p).length) with h | h
  · exact (Nat.not_prime_of_dvd_of_lt
      (Nat.eleven_dvd_of_palindrome (List.Palindrome.of_reverse_eq hpal) h) (by decide) hlarge hp).elim
  · exact h

private theorem prime_last_digit {p : ℕ} (hlarge : 5 < p) (hp : p.Prime) :
    p % 10 = 1 ∨ p % 10 = 3 ∨ p % 10 = 7 ∨ p % 10 = 9 := by
  have h₂ : p % 2 ≠ 0 := fun h => Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h)
    (by decide) (by omega) hp
  have h₅ : p % 5 ≠ 0 := fun h => Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h)
    (by decide) hlarge hp
  have hr₂ := Nat.mod_mod_of_dvd p (by decide : 2 ∣ 10)
  have hr₅ := Nat.mod_mod_of_dvd p (by decide : 5 ∣ 10)
  have hlt := Nat.mod_lt p (by decide : 0 < 10)
  omega

private theorem edge_pal (d k : ℕ) (hd : 0 < d) (hd' : d < 10) : IsPal (d * 10 ^ (k + 1) + d) := by
  let l := d :: List.replicate k 0 ++ [d]
  have heq : Nat.ofDigits 10 l = d * 10 ^ (k + 1) + d := by
    change Nat.ofDigits 10 ((d :: List.replicate k 0) ++ [d]) = _
    simp [Nat.ofDigits_append, Nat.ofDigits_cons, add_comm, mul_comm, pow_succ, mul_left_comm]
  have hdigs : Nat.digits 10 (Nat.ofDigits 10 l) = l := by
    refine Nat.digits_ofDigits 10 (by decide) l ?_ ?_
    · intro x hx
      change x ∈ d :: (List.replicate k 0 ++ [d]) at hx
      simp only [List.mem_cons, List.mem_append, List.mem_replicate, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | ⟨_, rfl⟩ | rfl <;> omega
    · intro h
      change (d :: List.replicate k 0 ++ [d]).getLast h ≠ 0
      simpa [List.getLast_append] using hd.ne'
  unfold IsPal
  rw [← heq, hdigs]
  exact (List.Palindrome.cons_concat d (by apply List.Palindrome.of_reverse_eq; simp)).reverse_eq

private theorem edge_bounds {p : ℕ} (hlen : 2 ≤ (Nat.digits 10 p).length) (hp : IsPal p) :
    (p % 10) * 10 ^ ((Nat.digits 10 p).length - 1) ≤ p ∧
    p < (p % 10 + 1) * 10 ^ ((Nat.digits 10 p).length - 1) := by
  obtain ⟨d, m, hm⟩ : ∃ d m, Nat.digits 10 p = d :: (m ++ [d]) := by
    have h := List.Palindrome.of_reverse_eq hp
    generalize Nat.digits 10 p = l at h hlen ⊢
    cases h with
    | nil => simp at hlen
    | singleton x => simp at hlen
    | cons_concat x hm => exact ⟨x, _, rfl⟩
  have hfront : d = p % 10 := by
    have h := Nat.ofDigits_digits 10 p
    rw [hm, Nat.ofDigits_cons] at h
    have hd : d < 10 := Nat.digits_lt_base (by decide) (hm ▸ (List.mem_cons_self : d ∈ d :: (m ++ [d])))
    rw [← h]
    simp [Nat.mod_eq_of_lt hd]
  have heq := Nat.ofDigits_digits 10 p
  rw [hm, List.cons_append.symm, Nat.ofDigits_append, Nat.ofDigits_singleton] at heq
  have hlow : Nat.ofDigits 10 (d :: m) < 10 ^ (d :: m).length := by
    apply Nat.ofDigits_lt_base_pow_length (by decide)
    intro x hx
    apply Nat.digits_lt_base (by decide) (m := p)
    rw [hm, ← List.cons_append]
    exact List.mem_append_left _ hx
  rw [hm, ← List.cons_append, List.length_append, List.length_singleton, Nat.add_sub_cancel,
    ← hfront]
  rw [Nat.add_mul, one_mul]
  rw [Nat.mul_comm (10 ^ (d :: m).length) d] at heq
  constructor <;> omega

private theorem length_lower {p : ℕ} (hp : 11 < p) : 2 ≤ (Nat.digits 10 p).length := by
  by_contra! h
  have hlt := (Nat.digits_length_le_iff (by decide : 1 < 10) p).mp (show _ ≤ 1 by omega)
  norm_num at hlt
  omega

private theorem same_length {p q : ℕ} (hpq : p < q) (hp : 11 < p)
    (hpop : Odd (Nat.digits 10 p).length) (hpoq : Odd (Nat.digits 10 q).length)
    (hnone : ∀ r, p < r → r < q → ¬ IsPal r) :
    (Nat.digits 10 p).length = (Nat.digits 10 q).length := by
  let a := (Nat.digits 10 p).length
  let b := (Nat.digits 10 q).length
  change a = b
  have hle : a ≤ b := by
    apply (Nat.digits_length_le_iff (by decide : 1 < 10) p).mpr
    exact hpq.trans (Nat.lt_base_pow_length_digits (by decide : 1 < 10))
  by_contra hne
  have hstep : a + 1 < b := by
    change Odd a at hpop
    change Odd b at hpoq
    obtain ⟨i, hi⟩ := hpop
    obtain ⟨j, hj⟩ := hpoq
    omega
  have ha : 2 ≤ a := length_lower hp
  have ha' : a - 1 + 1 = a := Nat.sub_add_cancel (by omega)
  have hr : IsPal (10 ^ a + 1) := by
    simpa [ha'] using edge_pal 1 (a - 1) (by decide) (by decide)
  have hplo : p < 10 ^ a + 1 := (Nat.lt_base_pow_length_digits (by decide : 1 < 10)).trans_le
    (Nat.le_add_right _ _)
  have hqhi : 10 ^ (a + 1) ≤ q := (Nat.lt_digits_length_iff (by decide : 1 < 10) q).mp hstep
  have hbetween : (10 : ℕ) ^ a + 1 < 10 ^ (a + 1) := by
    rw [pow_succ]
    have hpos : 0 < (10 : ℕ) ^ a := by positivity
    omega
  exact hnone _ hplo (hbetween.trans_le hqhi) hr

private theorem same_edge {p q : ℕ} (hpq : p < q) (hpl : 11 < p) (hp : p.Prime) (hq : q.Prime)
    (hpp : IsPal p) (hqp : IsPal q) (hlen : (Nat.digits 10 p).length = (Nat.digits 10 q).length)
    (hnone : ∀ r, p < r → r < q → ¬ IsPal r) : p % 10 = q % 10 := by
  let a := (Nat.digits 10 p).length - 1
  let place := 10 ^ a
  have hlenp := length_lower hpl
  have hlq : 11 < q := hpl.trans hpq
  obtain ⟨hpa, hpb⟩ := edge_bounds hlenp hpp
  obtain ⟨hqa, hqb⟩ := edge_bounds (length_lower hlq) hqp
  rw [← hlen] at hqa hqb
  change (p % 10) * place ≤ p at hpa
  change p < (p % 10 + 1) * place at hpb
  change (q % 10) * place ≤ q at hqa
  change q < (q % 10 + 1) * place at hqb
  have hle : p % 10 ≤ q % 10 := by
    by_contra! h
    exact (not_lt_of_ge ((Nat.mul_le_mul_right place h).trans hpa)) (hpq.trans hqb)
  by_contra hne
  have hgap : p % 10 + 1 < q % 10 := by
    have h₁ := prime_last_digit (by omega : 5 < p) hp
    have h₂ := prime_last_digit (by omega : 5 < q) hq
    omega
  let d := p % 10 + 1
  have hd : 0 < d := by dsimp [d]; omega
  have hd' : d < 10 := hgap.trans (Nat.mod_lt q (by decide))
  have ha : a - 1 + 1 = a := by dsimp [a]; omega
  have hr : IsPal (d * place + d) := by
    simpa [place, ha] using edge_pal d (a - 1) hd hd'
  have hrp : p < d * place + d := hpb.trans_le (Nat.le_add_right _ _)
  have hplace : 10 ≤ place := by
    change 10 ^ 1 ≤ 10 ^ a
    exact Nat.pow_le_pow_right (by decide) (by dsimp [a]; omega)
  have hrq : d * place + d < q := by
    have hdplace : d < place := hd'.trans_le hplace
    have hnext : d * place + d < (d + 1) * place := by
      rw [Nat.add_mul d 1 place, one_mul]
      exact Nat.add_lt_add_left hdplace _
    exact hnext.trans_le ((Nat.mul_le_mul_right place hgap).trans hqa)
  exact hnone _ hrp hrq hr

/-- Consecutive prime palindromes above the small cases have equal odd length and the same outer digit. -/
theorem pair_shape {p q : ℕ} (hqbig : 22 < q) (hpq : p < q) (hp : p.Prime) (hq : q.Prime)
    (hpp : IsPal p) (hqp : IsPal q) (hnone : ∀ r, p < r → r < q → ¬ IsPal r) :
    Odd (Nat.digits 10 q).length ∧ (Nat.digits 10 p).length = (Nat.digits 10 q).length ∧
      p % 10 = q % 10 := by
  have hpl : 11 < p := by
    by_contra! h
    exact hnone 22 (by omega) hqbig (by unfold IsPal; decide +kernel)
  have hpop := prime_odd_length hpl hp hpp
  have hpoq := prime_odd_length (by omega) hq hqp
  have hlen := same_length hpq hpl hpop hpoq hnone
  exact ⟨hpoq, hlen, same_edge hpq hpl hp hq hpp hqp hlen hnone⟩

private instance (n : ℕ) : Decidable (IsPal n) := by
  unfold IsPal
  infer_instance

private theorem small_certificate : ∀ p q : Fin 23, p.val < q.val → IsPal p.val → IsPal q.val →
    p.val.Prime → q.val.Prime →
    (∀ r : Fin 23, p.val < r.val → r.val < q.val → ¬ IsPal r.val) → q.val = 3 := by
  decide +kernel

/-- The only pair ending at most 22 is the consecutive prime pair ending at 3. -/
theorem small_pair {p q : ℕ} (hqsmall : q ≤ 22) (hpq : p < q) (hpp : IsPal p) (hqp : IsPal q)
    (hp : p.Prime) (hq : q.Prime) (hnone : ∀ r, p < r → r < q → ¬ IsPal r) : q = 3 :=
  small_certificate ⟨p, by omega⟩ ⟨q, by omega⟩ hpq hpp hqp hp hq (fun r => hnone r)

theorem three_is_upper : ∃ p < 3, IsPal p ∧ IsPal 3 ∧ p.Prime ∧ Nat.Prime 3 ∧
    ∀ r, p < r → r < 3 → ¬ IsPal r := by
  refine ⟨2, by decide, by decide +kernel, by decide +kernel, by decide, by decide, ?_⟩
  intro r hlo hhi
  omega

private def mirror (u : ℕ) : ℕ :=
  Nat.ofDigits 10 (((Nat.digits 10 u).drop 1).reverse ++ Nat.digits 10 u)

private theorem mirror_pal (u : ℕ) : IsPal (mirror u) := by
  let l := Nat.digits 10 u
  have hd : Nat.digits 10 (mirror u) = (l.drop 1).reverse ++ l := by
    unfold mirror
    apply Nat.digits_ofDigits 10 (by decide)
    · intro d hd
      exact Nat.digits_lt_base (by decide) (by
        rcases List.mem_append.mp hd with h | h
        · exact List.mem_of_mem_drop (List.mem_reverse.mp h)
        · exact h)
    · intro hn
      have hu : u ≠ 0 := by
        rintro rfl
        simp at hn
      have hl : Nat.digits 10 u ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hu
      rw [List.getLast_append_of_ne_nil _ hl]
      exact Nat.getLast_digit_ne_zero 10 hu
  unfold IsPal
  rw [hd]
  cases l with
  | nil => simp
  | cons a l => simp [List.reverse_append, List.reverse_cons, List.append_assoc]

private theorem mirror_bounds {u k : ℕ} (hlen : (Nat.digits 10 u).length = k + 1) :
    u * 10 ^ k ≤ mirror u ∧ mirror u < (u + 1) * 10 ^ k := by
  unfold mirror
  rw [Nat.ofDigits_append, List.length_reverse, List.length_drop, hlen, Nat.add_sub_cancel,
    Nat.ofDigits_digits, Nat.mul_comm (10 ^ k) u]
  have hb : Nat.ofDigits 10 ((Nat.digits 10 u).drop 1).reverse < 10 ^ k := by
    have hl : (((Nat.digits 10 u).drop 1).reverse).length = k := by simp [hlen]
    rw [← hl]
    apply Nat.ofDigits_lt_base_pow_length (by decide)
    intro d hd
    exact Nat.digits_lt_base (by decide) (List.mem_of_mem_drop (List.mem_reverse.mp hd))
  rw [Nat.add_mul, one_mul]
  omega

private theorem mirror_recovers {n k : ℕ} (hlen : (Nat.digits 10 n).length = 2 * k + 1)
    (hp : IsPal n) : (Nat.digits 10 (n / 10 ^ k)).length = k + 1 ∧ mirror (n / 10 ^ k) = n := by
  let l := Nat.digits 10 n
  have hrev : l.reverse = l := hp
  have hlen' : l.length = 2 * k + 1 := hlen
  have hl : (l.drop k).length = k + 1 := by rw [List.length_drop, hlen']; omega
  have hdigs : Nat.digits 10 (n / 10 ^ k) = l.drop k := by
    rw [Nat.self_div_pow_eq_ofDigits_drop _ _ (by decide : 2 ≤ 10)]
    apply Nat.digits_ofDigits 10 (by decide)
    · intro d hd
      exact Nat.digits_lt_base (by decide) (List.mem_of_mem_drop hd)
    · intro hn
      have hln : l ≠ [] := by
        intro h
        simp [h] at hlen'
      have hn0 : n ≠ 0 := Nat.digits_ne_nil_iff_ne_zero.mp hln
      rw [List.getLast_drop]
      exact Nat.getLast_digit_ne_zero 10 hn0
  have htake : l.take k = ((l.drop k).drop 1).reverse := by
    rw [List.drop_drop]
    conv_lhs => rw [← hrev]
    rw [List.take_reverse, hlen', show 2*k+1-k=k+1 by omega]
  refine ⟨hdigs ▸ hl, ?_⟩
  unfold mirror
  rw [hdigs, ← htake, List.take_append_drop]
  exact Nat.ofDigits_digits 10 n

private theorem consecutive_halves {p q k : ℕ} (hpq : p < q)
    (hlp : (Nat.digits 10 p).length = 2 * k + 1) (hlq : (Nat.digits 10 q).length = 2 * k + 1)
    (hpp : IsPal p) (hqp : IsPal q) (hnone : ∀ r, p < r → r < q → ¬ IsPal r) :
    q / 10 ^ k = p / 10 ^ k + 1 := by
  let u := p / 10 ^ k
  let v := q / 10 ^ k
  obtain ⟨hu, hpu⟩ := mirror_recovers hlp hpp
  obtain ⟨hv, hqv⟩ := mirror_recovers hlq hqp
  change mirror u = p at hpu
  change mirror v = q at hqv
  change (Nat.digits 10 u).length = k + 1 at hu
  change (Nat.digits 10 v).length = k + 1 at hv
  change v = u + 1
  have huv : u < v := by
    have hle : u ≤ v := Nat.div_le_div_right hpq.le
    apply lt_of_le_of_ne hle
    intro h
    rw [h, hqv] at hpu
    omega
  by_contra! hne
  have hmid : u + 1 < v := by omega
  have hmidlen : (Nat.digits 10 (u + 1)).length = k + 1 := by
    have hle : (Nat.digits 10 (u + 1)).length ≤ k + 1 := by
      apply (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr
      have hb := Nat.lt_base_pow_length_digits (by decide : 1 < 10) (m := v)
      rw [hv] at hb
      exact hmid.trans hb
    have hlt : k < (Nat.digits 10 (u + 1)).length := by
      apply (Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr
      have hb : 10 ^ k ≤ u := (Nat.lt_digits_length_iff (by decide : 1 < 10) _).mp (by omega)
      omega
    omega
  obtain ⟨hl, hh⟩ := mirror_bounds hmidlen
  obtain ⟨_, hpu'⟩ := mirror_bounds hu
  obtain ⟨hqv', _⟩ := mirror_bounds hv
  have hlt := (hpu ▸ hpu').trans_le hl
  have hgt := hh.trans_le ((Nat.mul_le_mul_right (10 ^ k) (Nat.succ_le_of_lt hmid)).trans (hqv ▸ hqv'))
  exact hnone _ hlt hgt (mirror_pal (u + 1))

set_option maxRecDepth 20000 in
private theorem three_digit_certificate : ∀ u : Fin 100, 10 ≤ u.val →
    (mirror u.val).Prime → (mirror (u.val + 1)).Prime →
    mirror (u.val + 1) ∈ ({191, 383, 797, 929} : Finset ℕ) := by
  decide +kernel

/-- Every pair ending below 10,000 ends at one of the five listed values. -/
theorem bounded_upper {p q : ℕ} (hqbound : q < 10000) (hpq : p < q) (hpp : IsPal p) (hqp : IsPal q)
    (hp : p.Prime) (hq : q.Prime) (hnone : ∀ r, p < r → r < q → ¬ IsPal r) :
    q ∈ ({3, 191, 383, 797, 929} : Finset ℕ) := by
  by_cases hsmall : q ≤ 22
  · rw [small_pair hsmall hpq hpp hqp hp hq hnone]
    decide
  have hlarge : 22 < q := Nat.lt_of_not_ge hsmall
  obtain ⟨⟨k, hk⟩, hlen, _⟩ := pair_shape hlarge hpq hp hq hpp hqp hnone
  have hmax : (Nat.digits 10 q).length ≤ 4 :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) q).mpr hqbound
  have hmin := length_lower (show 11 < q by omega)
  have hqk : (Nat.digits 10 q).length = 2 * 1 + 1 := by omega
  have hpk := hlen.trans hqk
  have hs := consecutive_halves hpq hpk hqk hpp hqp hnone
  obtain ⟨_, hpm⟩ := mirror_recovers hpk hpp
  obtain ⟨_, hqm⟩ := mirror_recovers hqk hqp
  have hpten : 100 ≤ p := (Nat.lt_digits_length_iff (by decide : 1 < 10) p).mp
    (show 2 < (Nat.digits 10 p).length by omega)
  have hpmax : p < 1000 := (Nat.digits_length_le_iff (by decide : 1 < 10) p).mp
    (show (Nat.digits 10 p).length ≤ 3 by omega)
  let u : Fin 100 := ⟨p / 10, by omega⟩
  have hu : 10 ≤ u.val := by dsimp [u]; omega
  have hp_m : mirror u.val = p := hpm
  have hs' : q / 10 = u.val + 1 := hs
  have hq_m : mirror (q / 10) = q := hqm
  rw [hs'] at hq_m
  rw [← hq_m]
  exact Finset.mem_insert_of_mem (three_digit_certificate u hu (hp_m ▸ hp) (hq_m ▸ hq))

/-- Finiteness for pairs with outer digit one or three. -/
def H1 : Prop :=
  {q : ℕ | 10000 ≤ q ∧ (q % 10 = 1 ∨ q % 10 = 3) ∧ (∃ p k : ℕ, p < q ∧ p % 10 = q % 10 ∧
    (Nat.digits 10 p).length = 2 * k + 1 ∧ (Nat.digits 10 q).length = 2 * k + 1 ∧
    q / 10 ^ k = p / 10 ^ k + 1 ∧ IsPal p ∧ IsPal q ∧ p.Prime ∧ q.Prime)}.Finite

/-- Finiteness for pairs with outer digit seven or nine. -/
def H2 : Prop :=
  {q : ℕ | 10000 ≤ q ∧ (q % 10 = 7 ∨ q % 10 = 9) ∧ (∃ p k : ℕ, p < q ∧ p % 10 = q % 10 ∧
    (Nat.digits 10 p).length = 2 * k + 1 ∧ (Nat.digits 10 q).length = 2 * k + 1 ∧
    q / 10 ^ k = p / 10 ^ k + 1 ∧ IsPal p ∧ IsPal q ∧ p.Prime ∧ q.Prime)}.Finite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a032594.main := by
  intro h1 h2
  have hpref : (↑({3, 191, 383, 797, 929} : Finset ℕ) : Set ℕ).Finite := Finset.finite_toSet _
  refine ((hpref.union h1).union h2).subset ?_
  rintro q ⟨p, hpq, hpp, hqp, hp, hq, hnone⟩
  by_cases hsmall : q < 10000
  · exact Or.inl (Or.inl (bounded_upper hsmall hpq hpp hqp hp hq hnone))
  have hlarge : 10000 ≤ q := Nat.le_of_not_gt hsmall
  obtain ⟨⟨k, hk⟩, hlen, hedge⟩ := pair_shape (by omega) hpq hp hq hpp hqp hnone
  have hqk : (Nat.digits 10 q).length = 2 * k + 1 := by omega
  have hpk := hlen.trans hqk
  have hs := consecutive_halves hpq hpk hqk hpp hqp hnone
  have hw : ∃ p k : ℕ, p < q ∧ p % 10 = q % 10 ∧
      (Nat.digits 10 p).length = 2 * k + 1 ∧ (Nat.digits 10 q).length = 2 * k + 1 ∧
      q / 10 ^ k = p / 10 ^ k + 1 ∧ IsPal p ∧ IsPal q ∧ p.Prime ∧ q.Prime :=
    ⟨p, k, hpq, hedge, hpk, hqk, hs, hpp, hqp, hp, hq⟩
  rcases prime_last_digit (by omega : 5 < q) hq with h | h | h | h
  · exact Or.inl (Or.inr ⟨hlarge, Or.inl h, hw⟩)
  · exact Or.inl (Or.inr ⟨hlarge, Or.inr h, hw⟩)
  · exact Or.inr ⟨hlarge, Or.inl h, hw⟩
  · exact Or.inr ⟨hlarge, Or.inr h, hw⟩

end OMA.R_oeis_a032594_R1
