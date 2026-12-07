import OMAStatements.S_oeis_a084029

namespace OMA.S_oeis_a084029
open Nat

private abbrev width (a : ℕ) := (digits 10 a).length
private abbrev ds (a : ℕ) := (digits 10 a).sum

private lemma step (m : ℕ) : ds m = m%10 + ds (m/10) := by
  cases m with
  | zero => decide
  | succ m => unfold ds; rw [digits_def' (by decide : 1 < 10) (succ_pos m), List.sum_cons]

-- Each padded digit of the complement adds to nine with the original digit.
private lemma complement (u a : ℕ) (h : a < 10^u) : ds a + ds (10^u-1-a) = 9*u := by
  induction u generalizing a with
  | zero =>
    obtain rfl : a = 0 := by simpa using h
    decide
  | succ u ih =>
    rw [pow_succ] at h ⊢
    have := ih (a/10) (by omega)
    rw [step a, step (10^u*10-1-a),
      show (10^u*10-1-a)/10 = 10^u-1-a/10 by omega,
      show (10^u*10-1-a)%10 = 9-a%10 by omega]
    omega

private lemma widthBound {n : ℕ} (hn : 36 ≤ n) : 18*width n ≤ n := by
  have hp (i : ℕ) : 18*(i+3) ≤ 10^(i+2) := by
    induction i with
    | zero => decide
    | succ i ih => rw [pow_succ (n := i+2)]; omega
  rcases h : width n with _|_|_|i
  all_goals try omega
  exact (hp i).trans ((lt_digits_length_iff (by decide : 1 < 10) n).mp (by change i+2 < width n; omega))

private lemma joined {a b k : ℕ} (ha : width a ≤ k) (hb : 0 < b) :
    width (a + 10^k*b) = k + width b ∧ ds (a + 10^k*b) = ds a + ds b := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le ha
  unfold width ds
  rw [← digits_append_zeroes_append_digits (k := v) (by decide) hb]
  simp [Nat.add_assoc]

private def glue (n a b j : ℕ) := 10^j*b + 10^(n-width a)*a

private lemma glueSpec {n W a b j : ℕ} (ha : 0 < a) (hb : 0 < b)
    (wa : width a ≤ W) (wb : width b ≤ W) (hj : j+W ≤ n-W) (hw : W ≤ n)
    (hs : ds b + ds a = n) (da : n ∣ a) (db : n ∣ b) :
    qualifies n (glue n a b j) ∧ glue n a b j % 10^(n-W) = 10^j*b := by
  have e := digits_base_pow_mul (b := 10) (k := j) (by decide) hb
  have h : width (10^j*b) ≤ n-W := by simp [width, e]; change j + width b ≤ _; omega
  have ⟨h₁, h₂⟩ := joined (k := n-width a) (h.trans (by omega)) ha
  have h₃ : ds (10^j*b) = ds b := by simp [ds, e]
  have lt := (digits_length_le_iff (by decide : 1 < 10) _).mp h
  have dvd : 10^(n-W) ∣ 10^(n-width a)*a := dvd_mul_of_dvd_left (pow_dvd_pow 10 (by omega)) _
  unfold glue
  refine ⟨⟨?_, dvd_add (dvd_mul_of_dvd_right db _) (dvd_mul_of_dvd_right da _), ?_⟩, ?_⟩
  · change width _ = _; omega
  · change ds _ = _; omega
  · simp [Nat.add_mod, mod_eq_zero_of_dvd dvd, mod_eq_of_lt lt]

-- Separate the blocks n and n*(10^u-1) by zeros, in both orders.
private lemma largeRow {n : ℕ} (hn : 20 ≤ n) :
    ∃ s : Finset ℕ, n ≤ s.card ∧ ∀ m ∈ s, qualifies n m := by
  let d := width n
  let u := (n-ds n)/9
  let W := u+d
  let A := n*(10^u-1)
  have h18 : 18*d ≤ n ∨ d = 2 ∧ ds n + 9*(n/10) = n := by
    by_cases h : 36 ≤ n
    · exact .inl (widthBound h)
    · have e : ∀ i : Fin 36, 20 ≤ i.val → width i.val = 2 ∧ ds i.val + 9*(i.val/10) = i.val := by decide +kernel
      exact .inr (e ⟨n, by omega⟩ hn)
  have h9 : ds n ≤ 9*d := by
    simpa [mul_comm] using List.sum_le_card_nsmul _ 9 fun x hx =>
      le_of_lt_succ (digits_lt_base (by decide) hx)
  have hmod : n%9 = ds n%9 := modEq_nine_digits_sum n
  have htotal : ds n + 9*u = n := by dsimp [u]; omega
  have hdu : d ≤ u := by omega
  have hW : 4*W ≤ n := by dsimp [W]; omega
  have hpow : n < 10^d := lt_base_pow_length_digits (by decide)
  have hnu : n < 10^u := hpow.trans_le (Nat.pow_le_pow_right (by decide) hdu)
  have hA : 0 < A := Nat.mul_pos (by omega) (by omega)
  have hWA : width A ≤ W := by
    apply (digits_length_le_iff (by decide : 1 < 10) _).mpr
    dsimp only [A, W]
    rw [pow_add, Nat.mul_comm (10^u)]
    exact (mul_le_mul_left _ (sub_le _ _)).trans_lt (mul_lt_mul_of_pos_right hpow (by positivity))
  have hsplit : A = (10^u-n) + 10^u*(n-1) := by
    dsimp only [A]
    zify [show 1 ≤ n by omega, show 1 ≤ 10^u by omega, hnu.le]
    ring
  have hsub : width (10^u-n) ≤ u := (digits_length_le_iff (by decide : 1 < 10) _).mpr (by omega)
  have hsumA : ds A = 9*u := by
    rw [hsplit, (joined hsub (show 0 < n-1 by omega)).2]
    have hc := complement u (n-1) (by omega)
    rwa [show 10^u-1-(n-1) = 10^u-n by omega, Nat.add_comm] at hc
  let K := n/2+1
  let f (p : Bool × Fin K) := if p.1 then glue n A n p.2 else glue n n A p.2
  have spec (p : Bool × Fin K) : qualifies n (f p) ∧
      f p % 10^(n-W) = 10^p.2.val * (if p.1 then n else A) := by
    obtain ⟨b,i⟩ := p
    have hi : i.val+W ≤ n-W := by have := i.isLt; dsimp [K] at this; omega
    have hd : width n ≤ W := Nat.le_add_left ..
    cases b <;> apply glueSpec <;> first | assumption | omega | exact dvd_rfl | exact dvd_mul_right ..
  have diff (i j : ℕ) : 10^i*A ≠ 10^j*n := by
    intro he
    have hc : 10^i*(10^u-1) = 10^j :=
      Nat.eq_of_mul_eq_mul_left (show 0 < n by omega) (by dsimp [A] at he; linarith)
    have hh := congrArg (fun x : ℕ => x%3) hc
    have hz : (10^u-1)%3 = 0 := by have := Nat.pow_mod 10 u 3; simp at this; omega
    simp [Nat.mul_mod, Nat.pow_mod, hz] at hh
  have same {z : ℕ} (hz : 0 < z) {i j : Fin K} (h : 10^i.val*z = 10^j.val*z) : i = j :=
    Fin.ext ((Nat.pow_right_inj (by decide : 1 < 10)).mp (Nat.eq_of_mul_eq_mul_right hz h))
  have inj : Function.Injective f := by
    rintro ⟨b,i⟩ ⟨c,j⟩ he
    have h := ((spec (b,i)).2.symm.trans (congrArg (· % 10^(n-W)) he)).trans (spec (c,j)).2
    cases b <;> cases c
    · exact congrArg _ (same hA h)
    · exact (diff _ _ h).elim
    · exact (diff _ _ h.symm).elim
    · exact congrArg _ (same (by omega : 0 < n) h)
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ inj]; simp [K]; omega
  · intro m hm
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hm
    exact (spec p).1
private def entries (n : ℕ) : Finset ℕ :=
  let step := n.lcm 9
  let base := 10^(n-1)
  let first := base + (n + step - base % step) % step
  (((List.range 105).map (fun i => first + step*i)).filter fun m =>
    (Nat.digits 10 m).sum == n && (Nat.digits 10 m).length == n).toFinset

private theorem small (j : Fin 20) : 0 < j.val → j.val ≠ 2 →
    j.val ≤ (entries j.val).card ∧ ∀ m ∈ entries j.val, qualifies j.val m := by
  revert j
  unfold qualifies
  decide +kernel
private theorem second (m : ℕ) : qualifies 2 m ↔ m = 20 := by
  constructor
  · intro h
    have hm : m < 100 := (Nat.digits_length_le_iff (by decide : 1 < 10) m).mp h.1.le
    have check : ∀ j : Fin 100, qualifies 2 j.val → j.val = 20 := by unfold qualifies; decide +kernel
    exact check ⟨m,hm⟩ h
  · rintro rfl
    unfold qualifies
    decide +kernel

end OMA.S_oeis_a084029

open OMA.S_oeis_a084029 in
theorem OMA.solution : type_of% @OMA.S_oeis_a084029.main := by
  exact ⟨second, fun n hn h2 => if h : 20 ≤ n then largeRow h else
    ⟨entries n, small ⟨n, by omega⟩ hn h2⟩⟩
