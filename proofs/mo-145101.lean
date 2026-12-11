import OMAStatements.S_mo_145101
import Mathlib

-- Problem: mo-145101
-- Upstream: https://mathoverflow.net/questions/145101
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_145101
open OMA.S_mo_145101 LaurentPolynomial

abbrev R := LaurentPolynomial ℚ

noncomputable def t (z : ℤ) : R := T z
noncomputable def d : R := t 1 - t (-1)

theorem tmul (a b : ℤ) : t a * t b = t (a + b) := (T_add a b).symm

theorem tz : t 0 = 1 := T_zero

theorem d_ne : d ≠ 0 := by
  intro h
  have h' := congrArg (fun p : R => p.coeff 1) (sub_eq_zero.mp h)
  norm_num [t, T_apply] at h'

theorem qsucc (m : ℕ) : qInt (m+1) = t m + t (-1) * qInt m := by
  unfold qInt
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  congr 1
  · congr 1
    simp
  · apply Finset.sum_congr rfl
    intro j _
    change T (((m+1 : ℕ) : ℤ) - 1 - 2 * (j.val+1 : ℕ)) =
      t (-1) * T ((m : ℤ) - 1 - 2 * (j.val : ℤ))
    unfold t
    rw [← T_add]
    congr 1
    push_cast
    ring

theorem dq (m : ℕ) : d * qInt m = t m - t (-(m : ℤ)) := by
  induction m with
  | zero => simp [qInt]
  | succ m ih =>
    rw [qsucc]
    calc
      d * (t m + t (-1) * qInt m) =
          d * t m + t (-1) * (d * qInt m) := by ring
      _ = t (m+1 : ℕ) - t (-((m+1 : ℕ) : ℤ)) := by
        rw [ih, d, sub_mul, mul_sub, tmul, tmul, tmul]
        push_cast
        rw [show (1 : ℤ) + m = m + 1 by ring,
          show (-1 : ℤ) + -(m : ℤ) = -(m+1) by ring]
        ring

noncomputable def Q (z : ℤ) : R :=
  if 0 ≤ z then qInt z.toNat else -qInt (-z).toNat

theorem Qnat (m : ℕ) : Q m = qInt m := by simp [Q]
theorem Qzero : Q 0 = 0 := by simp [Q, qInt]
theorem dQ (z : ℤ) : d * Q z = t z - t (-z) := by
  unfold Q
  split_ifs with h
  · rw [dq, Int.toNat_of_nonneg h]
  · rw [mul_neg, dq, Int.toNat_of_nonneg (by omega : 0 ≤ -z), neg_neg]
    ring

noncomputable def A (n k : ℤ) : R := Q (n-k)
noncomputable def B (k : ℤ) : R := Q k
noncomputable def Cmt (n k : ℤ) : R :=
  A n k * B (k+1) - B k * A n (k-1)

theorem comm (n k : ℤ) : d * Cmt n k = t (n-2*k) - t (2*k-n) := by
  apply mul_left_cancel₀ d_ne
  calc
    d * (d * Cmt n k) =
      (d * Q (n-k)) * (d * Q (k+1)) -
      (d * Q k) * (d * Q (n-(k-1))) := by unfold Cmt A B; ring
    _ = d * (t (n-2*k) - t (2*k-n)) := by
      rw [dQ, dQ, dQ, dQ]
      simp only [d, sub_mul, mul_sub, tmul]
      have h1 : n - k + (k + 1) = n+1 := by ring
      have h2 : -(n-k) + -(k+1) = -(n+1) := by ring
      have h3 : k + (n-(k-1)) = n+1 := by ring
      have h4 : -k + -(n-(k-1)) = -(n+1) := by ring
      rw [h1, h2, h3, h4]
      ring_nf

theorem q3 : qInt 3 = t 2 + 1 + t (-2) := by
  unfold qInt
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  norm_num [t, T_zero]
  ring

theorem cmt_rec (n k : ℤ) :
    Cmt n (k+2) - (qInt 3 - 1) * Cmt n (k+1) + Cmt n k = 0 := by
  apply mul_left_cancel₀ d_ne
  rw [mul_zero]
  calc
    _ = d * Cmt n (k+2) - (qInt 3 - 1) * (d * Cmt n (k+1)) +
      d * Cmt n k := by ring
    _ = 0 := by
      simp only [comm, q3, sub_mul, mul_sub, add_mul, tmul]
      ring_nf

theorem serreE (n k : ℤ) :
    A n k * (A n (k+1) * (A n (k+2) * B (k+3))) -
    qInt 3 * (A n k * (A n (k+1) * (B (k+2) * A n (k+1)))) +
    qInt 3 * (A n k * (B (k+1) * (A n k * A n (k+1)))) -
    B k * (A n (k-1) * (A n k * A n (k+1))) = 0 := by
  have h := cmt_rec n k
  simp only [Cmt] at h
  rw [show k + 2 + 1 = k + 3 by ring, show k + 2 - 1 = k + 1 by ring,
    show k + 1 - 1 = k by ring, show k + 1 + 1 = k + 2 by ring] at h
  linear_combination A n k * A n (k+1) * h

theorem serreF (n k : ℤ) :
    B k * (B (k-1) * (B (k-2) * A n (k-3))) -
    qInt 3 * (B k * (B (k-1) * (A n (k-2) * B (k-1)))) +
    qInt 3 * (B k * (A n (k-1) * (B k * B (k-1)))) -
    A n k * (B (k+1) * (B k * B (k-1))) = 0 := by
  have h := serreE n (n-k)
  simp only [A, B] at h ⊢
  ring_nf at h ⊢
  exact h


def Good (n : ℕ) (k : ℤ) : Prop := 0 ≤ k ∧ k ≤ n
instance (n : ℕ) (k : ℤ) : Decidable (Good n k) := by unfold Good; infer_instance

def idx (n : ℕ) (k : ℤ) (h : Good n k) : Fin (n+1) :=
  ⟨k.toNat, by unfold Good at h; omega⟩

theorem idx_val (n : ℕ) (k : ℤ) (h : Good n k) : ((idx n k h).val : ℤ) = k :=
  Int.toNat_of_nonneg h.1

theorem good_val {n : ℕ} (k : Fin (n+1)) : Good n k.val := by
  unfold Good
  have := k.isLt
  omega

theorem idx_fin {n : ℕ} (k : Fin (n+1)) : idx n k.val (good_val k) = k := by
  apply Fin.ext
  simp [idx]

noncomputable def ex (n : ℕ) (v : Fin (n+1) × ℤ → R) (k m : ℤ) : R :=
  if h : Good n k then v (idx n k h, m) else 0

theorem ex_at {n : ℕ} (v : Fin (n+1) × ℤ → R) (k : Fin (n+1)) (m : ℤ) :
    ex n v k.val m = v (k,m) := by
  rw [ex, dif_pos (good_val k), idx_fin]

noncomputable def afShift (n : ℕ) (a b : ℤ) (c : ℤ → ℤ → R) (v : AffMod n) : AffMod n :=
  v.sum fun p x =>
    if h : Good n ((p.1.val : ℤ)-a) then
      Finsupp.single (idx n ((p.1.val : ℤ)-a) h, p.2-b)
        (c ((p.1.val : ℤ)-a) (p.2-b) * x)
    else 0

theorem ex_shift (n : ℕ) (a b : ℤ) (c : ℤ → ℤ → R)
    (v : AffMod n) (k m : ℤ) (hk : Good n k) :
    ex n (afShift n a b c v) k m  = c k m * ex n v (k+a) (m+b) := by
  unfold ex
  rw [dif_pos hk]
  split_ifs with hka
  · rw [afShift, Finsupp.sum_apply, Finsupp.sum]
    let p : Fin (n+1) × ℤ := (idx n (k+a) hka, m+b)
    rw [Finset.sum_eq_single p]
    · have hi : ((p.1.val : ℕ) : ℤ)-a = k := by
        dsimp [p]
        rw [idx_val]
        ring
      simp only [hi, dif_pos hk, Finsupp.single_apply, p]
      rw [show m + b - b = m by ring]
      simp
    · intro r _ hr
      split_ifs with h
      · rw [Finsupp.single_apply, if_neg]
        intro he
        apply hr
        apply Prod.ext
        · apply Fin.ext
          have he' := congrArg (fun z : Fin (n+1) × ℤ => (z.1.val : ℤ)) he
          dsimp at he'
          rw [idx_val, idx_val] at he'
          have hp : ((p.1.val : ℕ) : ℤ) = k+a := idx_val n _ hka
          omega
        · have := congrArg Prod.snd he
          dsimp [p] at *
          omega
      · rfl
    · intro hp
      have hv : v p = 0 := by simpa [Finsupp.mem_support_iff] using hp
      simp [hv]
  · rw [mul_zero, afShift, Finsupp.sum_apply, Finsupp.sum]
    apply Finset.sum_eq_zero
    intro r _
    split_ifs with h
    · rw [Finsupp.single_apply, if_neg]
      intro he
      apply hka
      have he' := congrArg (fun z : Fin (n+1) × ℤ => (z.1.val : ℤ)) he
      dsimp at he'
      rw [idx_val, idx_val] at he'
      have hg := good_val r.1
      rwa [show k+a = (r.1.val : ℤ) by omega]
    · rfl


abbrev V := ℤ → ℤ → R
noncomputable def E (n : ℕ) (b : ℤ) (w : V) : V :=
  fun k m => A n k * w (k+1) (m+b)
noncomputable def F (b : ℤ) (w : V) : V :=
  fun k m => B k * w (k-1) (m+b)
noncomputable def K (n : ℕ) (w : V) : V := fun k m => t (n-2*k) * w k m
noncomputable def L (n : ℕ) (w : V) : V := fun k m => t (2*k-n) * w k m
noncomputable def D (w : V) : V := fun k m => t m * w k m

theorem LK (n : ℕ) (w : V) : L n (K n w) = w := by
  funext k m
  simp only [L, K, ← mul_assoc, tmul]
  rw [show 2*k-n+(n-2*k) = 0 by ring, tz, one_mul]

theorem KL (n : ℕ) (w : V) : K n (L n w) = w := by
  funext k m
  simp only [L, K, ← mul_assoc, tmul]
  rw [show (n:ℤ)-2*k+(2*k-n) = 0 by ring, tz, one_mul]

theorem KE (n : ℕ) (b : ℤ) (w : V) : K n (E n b w) = t 2 • E n b (K n w) := by
  funext k m
  simp only [K, E, Pi.smul_apply, smul_eq_mul]
  calc
    _ = t (n-2*k) * (A n k * w (k+1) (m+b)) := rfl
    _ = t 2 * t (n-2*(k+1)) * (A n k * w (k+1) (m+b)) := by rw [tmul]; congr 1; congr 1; ring
    _ = _ := by ring

theorem KF (n : ℕ) (b : ℤ) (w : V) : K n (F b w) = t (-2) • F b (K n w) := by
  funext k m
  simp only [K, F, Pi.smul_apply, smul_eq_mul]
  calc
    _ = t (-2) * t (n-2*(k-1)) * (B k * w (k-1) (m+b)) := by rw [tmul]; congr 1; congr 1; ring
    _ = _ := by ring

theorem LF (n : ℕ) (b : ℤ) (w : V) : L n (F b w) = t 2 • F b (L n w) := by
  funext k m
  simp only [L, F, Pi.smul_apply, smul_eq_mul]
  calc
    _ = t 2 * t (2*(k-1)-n) * (B k * w (k-1) (m+b)) := by rw [tmul]; congr 1; congr 1; ring
    _ = _ := by ring

theorem LE (n : ℕ) (b : ℤ) (w : V) : L n (E n b w) = t (-2) • E n b (L n w) := by
  funext k m
  simp only [L, E, Pi.smul_apply, smul_eq_mul]
  calc
    _ = t (-2) * t (2*(k+1)-n) * (A n k * w (k+1) (m+b)) := by rw [tmul]; congr 1; congr 1; ring
    _ = _ := by ring

theorem DE (n : ℕ) (b : ℤ) (w : V) : D (E n b w) = t (-b) • E n b (D w) := by
  funext k m
  simp only [D, E, Pi.smul_apply, smul_eq_mul]
  calc
    _ = t (-b) * t (m+b) * (A n k * w (k+1) (m+b)) := by rw [tmul]; congr 1; congr 1; ring
    _ = _ := by ring

theorem DF (b : ℤ) (w : V) : D (F b w) = t (-b) • F b (D w) := by
  funext k m
  simp only [D, F, Pi.smul_apply, smul_eq_mul]
  calc
    _ = t (-b) * t (m+b) * (B k * w (k-1) (m+b)) := by rw [tmul]; congr 1; congr 1; ring
    _ = _ := by ring

theorem EF (n : ℕ) (b : ℤ) (w : V) :
    d • (E n b (F (-b) w) - F (-b) (E n b w)) = K n w - L n w := by
  funext k m
  simp only [E, F, K, L, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [show k+1-1=k by ring, show k-1+1=k by ring,
    show m+b+(-b)=m by ring, show m+(-b)+b=m by ring]
  have h := comm n k
  unfold Cmt at h
  linear_combination w k m * h

theorem FE (n : ℕ) (b : ℤ) (w : V) :
    d • (F b (E n (-b) w) - E n (-b) (F b w)) = L n w - K n w := by
  funext k m
  simp only [E, F, K, L, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [show k+1-1=k by ring, show k-1+1=k by ring,
    show m+b+(-b)=m by ring, show m+(-b)+b=m by ring]
  have h := comm n k
  unfold Cmt at h
  linear_combination -w k m * h

theorem EE (n : ℕ) (a b : ℤ) (w : V) : E n a (E n b w) = E n b (E n a w) := by
  funext k m
  simp only [E]
  rw [show m+a+b=m+b+a by ring]

theorem FF (a b : ℤ) (w : V) : F a (F b w) = F b (F a w) := by
  funext k m
  simp only [F]
  rw [show m+a+b=m+b+a by ring]

theorem SE (n : ℕ) (a b : ℤ) (w : V) :
    E n a (E n a (E n a (F b w))) -
    qInt 3 • E n a (E n a (F b (E n a w))) +
    qInt 3 • E n a (F b (E n a (E n a w))) -
    F b (E n a (E n a (E n a w))) = 0 := by
  funext k m
  simp only [E, F, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul]
  ring_nf
  have h := serreE n k
  ring_nf at h
  linear_combination w (2+k) (m+a*3+b) * h

theorem SF (n : ℕ) (a b : ℤ) (w : V) :
    F a (F a (F a (E n b w))) -
    qInt 3 • F a (F a (E n b (F a w))) +
    qInt 3 • F a (E n b (F a (F a w))) -
    E n b (F a (F a (F a w))) = 0 := by
  funext k m
  simp only [E, F, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul]
  ring_nf
  have h := serreF n k
  ring_nf at h
  linear_combination w (-2+k) (m+a*3+b) * h


theorem afT1 (n : ℕ) (v : AffMod n) : affT1 n v =
    afShift n 0 0 (fun k _ => t (n-2*k)) v := by
  unfold affT1 afShift
  congr 1
  funext p x
  simp [good_val p.1, idx_fin, t]

theorem afT0 (n : ℕ) (v : AffMod n) : affT0 n v =
    afShift n 0 0 (fun k _ => t (2*k-n)) v := by
  unfold affT0 afShift
  congr 1
  funext p x
  simp [good_val p.1, idx_fin, t]

theorem afD (n : ℕ) (v : AffMod n) : affD n v =
    afShift n 0 0 (fun _ m => t m) v := by
  unfold affD afShift
  congr 1
  funext p x
  simp [good_val p.1, idx_fin, t]

theorem afE1 (n : ℕ) (v : AffMod n) : affE1 n v =
    afShift n 1 0 (fun k _ => A n k) v := by
  unfold affE1 afShift
  congr 1
  funext p x
  have hp := p.1.isLt
  have he : Good n ((p.1.val : ℤ)-1) ↔ 0 < p.1.val := by unfold Good; omega
  by_cases h : 0 < p.1.val
  · rw [if_pos h, dif_pos (he.mpr h)]
    have hi : idx n ((p.1.val : ℤ)-1) (he.mpr h) =
        ⟨p.1.val-1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hp⟩ := by
      apply Fin.ext
      unfold idx
      simp
    have hq : (n:ℤ) - ((p.1.val : ℤ)-1) = (n+1-p.1.val : ℕ) := by omega
    rw [hi, sub_zero]
    simp only [A, hq, Qnat]
  · rw [if_neg h, dif_neg (fun hh => h (he.mp hh))]

theorem afF1 (n : ℕ) (v : AffMod n) : affF1 n v =
    afShift n (-1) 0 (fun k _ => B k) v := by
  unfold affF1 afShift
  congr 1
  funext p x
  have hp := p.1.isLt
  have he : Good n ((p.1.val : ℤ)-(-1)) ↔ p.1.val+1 < n+1 := by unfold Good; omega
  by_cases h : p.1.val+1 < n+1
  · rw [dif_pos h, dif_pos (he.mpr h)]
    have hi : idx n ((p.1.val : ℤ)-(-1)) (he.mpr h) = ⟨p.1.val+1,h⟩ := by
      apply Fin.ext
      unfold idx
      simp
    have hq : (p.1.val : ℤ)-(-1) = (p.1.val+1 : ℕ) := by omega
    rw [hi, sub_zero]
    simp only [B, hq, Qnat]
  · rw [dif_neg h, dif_neg (fun hh => h (he.mp hh))]

theorem afE0 (n : ℕ) (v : AffMod n) : affE0 n v =
    afShift n (-1) (-1) (fun k _ => B k) v := by
  unfold affE0 afShift
  congr 1
  funext p x
  have hp := p.1.isLt
  have he : Good n ((p.1.val : ℤ)-(-1)) ↔ p.1.val+1 < n+1 := by unfold Good; omega
  by_cases h : p.1.val+1 < n+1
  · rw [dif_pos h, dif_pos (he.mpr h)]
    have hi : idx n ((p.1.val : ℤ)-(-1)) (he.mpr h) = ⟨p.1.val+1,h⟩ := by
      apply Fin.ext
      unfold idx
      simp
    have hq : (p.1.val : ℤ)-(-1) = (p.1.val+1 : ℕ) := by omega
    rw [hi, sub_neg_eq_add]
    simp only [B, hq, Qnat]
  · rw [dif_neg h, dif_neg (fun hh => h (he.mp hh))]

theorem afF0 (n : ℕ) (v : AffMod n) : affF0 n v =
    afShift n 1 1 (fun k _ => A n k) v := by
  unfold affF0 afShift
  congr 1
  funext p x
  have hp := p.1.isLt
  have he : Good n ((p.1.val : ℤ)-1) ↔ 0 < p.1.val := by unfold Good; omega
  by_cases h : 0 < p.1.val
  · rw [if_pos h, dif_pos (he.mpr h)]
    have hi : idx n ((p.1.val : ℤ)-1) (he.mpr h) =
        ⟨p.1.val-1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hp⟩ := by
      apply Fin.ext
      unfold idx
      simp
    have hq : (n:ℤ) - ((p.1.val : ℤ)-1) = (n+1-p.1.val : ℕ) := by omega
    rw [hi]
    simp only [A, hq, Qnat]
  · rw [if_neg h, dif_neg (fun hh => h (he.mp hh))]

def Rel (n : ℕ) (v : Fin (n+1) × ℤ → R) (w : V) : Prop :=
  ∀ (k : Fin (n+1)) (m : ℤ), v (k,m) = w k.val m

theorem rel_ex (n : ℕ) (v : Fin (n+1) × ℤ → R) : Rel n v (ex n v) :=
  fun k m => (ex_at v k m).symm

theorem rel_shift (n : ℕ) (a b : ℤ) (c : ℤ → ℤ → R)
    (hc : ∀ k m, Good n k → ¬ Good n (k+a) → c k m = 0)
    {v : AffMod n} {w : V} (h : Rel n v w) :
    Rel n (afShift n a b c v) (fun k m => c k m * w (k+a) (m+b)) := by
  intro k m
  rw [← ex_at (afShift n a b c v) k m, ex_shift n a b c v k.val m (good_val k)]
  unfold ex
  split_ifs with hk
  · rw [h, idx_val]
  · simp only [hc _ _ (good_val k) hk, zero_mul, mul_zero]

theorem relA (n : ℕ) (k _m : ℤ) (hk : Good n k) (h : ¬ Good n (k+1)) :
    A n k = 0 := by
  unfold Good at *
  have he : (n:ℤ)-k = 0 := by omega
  rw [A, he, Qzero]

theorem relB (n : ℕ) (k _m : ℤ) (hk : Good n k) (h : ¬ Good n (k-1)) :
    B k = 0 := by
  unfold Good at *
  have he : k = 0 := by omega
  rw [B, he, Qzero]

theorem relT1 {n : ℕ} {v : AffMod n} {w : V} (h : Rel n v w) :
    Rel n (affT1 n v) (K n w) := by
  rw [afT1]
  simpa only [Rel, K, add_zero] using rel_shift n 0 0 (fun k _ => t (n-2*k))
    (by intro k m hk hh; exact (hh (by simpa using hk)).elim) h

theorem relT0 {n : ℕ} {v : AffMod n} {w : V} (h : Rel n v w) :
    Rel n (affT0 n v) (L n w) := by
  rw [afT0]
  simpa only [Rel, L, add_zero] using rel_shift n 0 0 (fun k _ => t (2*k-n))
    (by intro k m hk hh; exact (hh (by simpa using hk)).elim) h

theorem relD {n : ℕ} {v : AffMod n} {w : V} (h : Rel n v w) :
    Rel n (affD n v) (D w) := by
  rw [afD]
  simpa only [Rel, D, add_zero] using rel_shift n 0 0 (fun _ m => t m)
    (by intro k m hk hh; exact (hh (by simpa using hk)).elim) h

theorem relE1 {n : ℕ} {v : AffMod n} {w : V} (h : Rel n v w) :
    Rel n (affE1 n v) (E n 0 w) := by
  rw [afE1]
  exact rel_shift n 1 0 (fun k _ => A n k) (relA n) h

theorem relF1 {n : ℕ} {v : AffMod n} {w : V} (h : Rel n v w) :
    Rel n (affF1 n v) (F 0 w) := by
  rw [afF1]
  simpa only [Rel, F, sub_eq_add_neg] using rel_shift n (-1) 0 (fun k _ => B k)
    (by simpa only [sub_eq_add_neg] using relB n) h

theorem relE0 {n : ℕ} {v : AffMod n} {w : V} (h : Rel n v w) :
    Rel n (affE0 n v) (F (-1) w) := by
  rw [afE0]
  simpa only [Rel, F, sub_eq_add_neg] using rel_shift n (-1) (-1) (fun k _ => B k)
    (by simpa only [sub_eq_add_neg] using relB n) h

theorem relF0 {n : ℕ} {v : AffMod n} {w : V} (h : Rel n v w) :
    Rel n (affF0 n v) (E n 1 w) := by
  rw [afF0]
  exact rel_shift n 1 1 (fun k _ => A n k) (relA n) h


abbrev ER (n : ℕ) (v : EvalMod n) (w : V) := Rel n (fun p => v p.1) w
abbrev AR (n : ℕ) (v : AffMod n) (w : V) := Rel n v w

theorem erT1 {n : ℕ} {v : EvalMod n} {w : V} (h : ER n v w) :
    ER n (evalT1 n v) (K n w) := by
  intro k m
  change t _ * v k = t _ * w k.val m
  exact congrArg (t _ * ·) (h k m)

theorem erT0 {n : ℕ} {v : EvalMod n} {w : V} (h : ER n v w) :
    ER n (evalT0 n v) (L n w) := by
  intro k m
  change t _ * v k = t _ * w k.val m
  exact congrArg (t _ * ·) (h k m)

theorem erE1 {n : ℕ} {v : EvalMod n} {w : V} (h : ER n v w) :
    ER n (evalE1 n v) (E n 0 w) := by
  intro k m
  change evalE1 n v k = A n k.val * w (k.val+1) (m+0)
  unfold evalE1
  split_ifs with hk
  · have he : (n:ℤ) - (k.val : ℤ) = (n-k.val : ℕ) := by
      have := k.isLt
      omega
    rw [A, he, Qnat, add_zero]
    exact congrArg (fun x => qInt (n-k.val) * x) (h ⟨k.val+1,hk⟩ m)
  · have he : (n:ℤ)-(k.val:ℤ) = 0 := by
      have := k.isLt
      omega
    rw [A, he, Qzero, zero_mul]

theorem erF1 {n : ℕ} {v : EvalMod n} {w : V} (h : ER n v w) :
    ER n (evalF1 n v) (F 0 w) := by
  intro k m
  change evalF1 n v k = B k.val * w (k.val-1) (m+0)
  unfold evalF1
  split_ifs with hk
  · rw [B, Qnat, add_zero]
    have hv := h ⟨k.val-1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ m
    change v _ = w ((k.val-1 : ℕ) : ℤ) m at hv
    rw [hv, Nat.cast_sub (by omega : 1 ≤ k.val)]
    norm_num
  · have he : (k.val : ℤ) = 0 := by omega
    rw [B, he, Qzero, zero_mul]

theorem erSub {n : ℕ} {v u : EvalMod n} {w z : V} (h : ER n v w) (g : ER n u z) :
    ER n (v-u) (w-z) := by
  intro k m
  exact congrArg₂ (· - ·) (h k m) (g k m)

theorem erAdd {n : ℕ} {v u : EvalMod n} {w z : V} (h : ER n v w) (g : ER n u z) :
    ER n (v+u) (w+z) := by
  intro k m
  exact congrArg₂ (· + ·) (h k m) (g k m)

theorem erSM {n : ℕ} {v : EvalMod n} {w : V} (r : R) (h : ER n v w) :
    ER n (r • v) (r • w) := by
  intro k m
  exact congrArg (r * ·) (h k m)

theorem erZero (n : ℕ) : ER n 0 0 := by intro k m; rfl

theorem erEq {n : ℕ} {v u : EvalMod n} {w z : V} (h : ER n v w) (g : ER n u z)
    (he : w = z) : v = u := by
  funext k
  exact (h k 0).trans ((congrFun (congrFun he k.val) 0).trans (g k 0).symm)

theorem arSub {n : ℕ} {v u : AffMod n} {w z : V} (h : AR n v w) (g : AR n u z) :
    AR n (v-u) (w-z) := by
  intro k m
  rw [Finsupp.sub_apply, Pi.sub_apply, Pi.sub_apply, h k m, g k m]

theorem arAdd {n : ℕ} {v u : AffMod n} {w z : V} (h : AR n v w) (g : AR n u z) :
    AR n (v+u) (w+z) := by
  intro k m
  rw [Finsupp.add_apply, Pi.add_apply, Pi.add_apply, h k m, g k m]

theorem arSM {n : ℕ} {v : AffMod n} {w : V} (r : R) (h : AR n v w) :
    AR n (r • v) (r • w) := by
  intro k m
  rw [Finsupp.smul_apply, Pi.smul_apply, Pi.smul_apply, h k m]

theorem arZero (n : ℕ) : AR n 0 0 := by intro k m; rfl

theorem arEq {n : ℕ} {v u : AffMod n} {w z : V} (h : AR n v w) (g : AR n u z)
    (he : w = z) : v = u := by
  apply Finsupp.ext
  intro p
  exact (h p.1 p.2).trans ((congrFun (congrFun he p.1.val) p.2).trans (g p.1 p.2).symm)

theorem eval_relations (n : ℕ) (v : EvalMod n) :
      evalT0 n (evalT1 n v) = v ∧
      evalT1 n (evalT0 n v) = v ∧
      evalT1 n (evalE1 n v) = (T 2 : R) • evalE1 n (evalT1 n v) ∧
      evalT1 n (evalF1 n v) = (T (-2) : R) • evalF1 n (evalT1 n v) ∧
      evalT0 n (evalE0 n v) = (T 2 : R) • evalE0 n (evalT0 n v) ∧
      evalT0 n (evalF0 n v) = (T (-2) : R) • evalF0 n (evalT0 n v) ∧
      (T 1 - T (-1) : R) • (evalE1 n (evalF1 n v) - evalF1 n (evalE1 n v)) =
        evalT1 n v - evalT0 n v ∧
      (T 1 - T (-1) : R) • (evalE0 n (evalF0 n v) - evalF0 n (evalE0 n v)) =
        evalT0 n v - evalT1 n v ∧
      evalE0 n (evalF1 n v) = evalF1 n (evalE0 n v) ∧
      evalE1 n (evalF0 n v) = evalF0 n (evalE1 n v) ∧
      evalE1 n (evalE1 n (evalE1 n (evalE0 n v)))
        - qInt 3 • evalE1 n (evalE1 n (evalE0 n (evalE1 n v)))
        + qInt 3 • evalE1 n (evalE0 n (evalE1 n (evalE1 n v)))
        - evalE0 n (evalE1 n (evalE1 n (evalE1 n v))) = 0 ∧
      evalE0 n (evalE0 n (evalE0 n (evalE1 n v)))
        - qInt 3 • evalE0 n (evalE0 n (evalE1 n (evalE0 n v)))
        + qInt 3 • evalE0 n (evalE1 n (evalE0 n (evalE0 n v)))
        - evalE1 n (evalE0 n (evalE0 n (evalE0 n v))) = 0 := by
  let w := ex n (fun p => v p.1)
  have h : ER n v w := rel_ex n _
  have e := erE1 h
  have f := erF1 h
  unfold evalE0 evalF0
  refine ⟨erEq (erT0 (erT1 h)) h (LK n w),
    erEq (erT1 (erT0 h)) h (KL n w),
    erEq (erT1 e) (erSM _ (erE1 (erT1 h))) (KE n 0 w),
    erEq (erT1 f) (erSM _ (erF1 (erT1 h))) (KF n 0 w),
    erEq (erT0 f) (erSM _ (erF1 (erT0 h))) (LF n 0 w),
    erEq (erT0 e) (erSM _ (erE1 (erT0 h))) (LE n 0 w),
    erEq (erSM _ (erSub (erE1 f) (erF1 e))) (erSub (erT1 h) (erT0 h)) (by simpa [d, t] using EF n 0 w),
    erEq (erSM _ (erSub (erF1 e) (erE1 f))) (erSub (erT0 h) (erT1 h)) (by simpa [d, t] using FE n 0 w),
    rfl, rfl, ?_, ?_⟩
  · exact erEq (erSub (erAdd (erSub (erE1 (erE1 (erE1 f))) (erSM _ (erE1 (erE1 (erF1 e)))))
      (erSM _ (erE1 (erF1 (erE1 e))))) (erF1 (erE1 (erE1 e)))) (erZero n) (SE n 0 0 w)
  · exact erEq (erSub (erAdd (erSub (erF1 (erF1 (erF1 e))) (erSM _ (erF1 (erF1 (erE1 f)))))
      (erSM _ (erF1 (erE1 (erF1 f))))) (erE1 (erF1 (erF1 f)))) (erZero n) (SF n 0 0 w)

theorem aff_relations (n : ℕ) (v : AffMod n) :
        affT0 n (affT1 n v) = v ∧
        affT1 n (affT0 n v) = v ∧
        affD n (affE1 n v) = affE1 n (affD n v) ∧
        affD n (affF1 n v) = affF1 n (affD n v) ∧
        affD n (affE0 n v) = (T 1 : R) • affE0 n (affD n v) ∧
        affD n (affF0 n v) = (T (-1) : R) • affF0 n (affD n v) ∧
        (T 1 - T (-1) : R) • (affE1 n (affF1 n v) - affF1 n (affE1 n v)) =
          affT1 n v - affT0 n v ∧
        (T 1 - T (-1) : R) • (affE0 n (affF0 n v) - affF0 n (affE0 n v)) =
          affT0 n v - affT1 n v ∧
        affE0 n (affF1 n v) = affF1 n (affE0 n v) ∧
        affE1 n (affF0 n v) = affF0 n (affE1 n v) ∧
        affE1 n (affE1 n (affE1 n (affE0 n v)))
          - qInt 3 • affE1 n (affE1 n (affE0 n (affE1 n v)))
          + qInt 3 • affE1 n (affE0 n (affE1 n (affE1 n v)))
          - affE0 n (affE1 n (affE1 n (affE1 n v))) = 0 ∧
        affE0 n (affE0 n (affE0 n (affE1 n v)))
          - qInt 3 • affE0 n (affE0 n (affE1 n (affE0 n v)))
          + qInt 3 • affE0 n (affE1 n (affE0 n (affE0 n v)))
          - affE1 n (affE0 n (affE0 n (affE0 n v))) = 0 := by
  let w := ex n v
  have h : AR n v w := rel_ex n _
  have e := relE1 h
  have f := relF1 h
  have e0 := relE0 h
  have f0 := relF0 h
  refine ⟨arEq (relT0 (relT1 h)) h (LK n w),
    arEq (relT1 (relT0 h)) h (KL n w),
    arEq (relD e) (relE1 (relD h)) (by simpa [tz] using DE n 0 w),
    arEq (relD f) (relF1 (relD h)) (by simpa [tz] using DF 0 w),
    arEq (relD e0) (arSM _ (relE0 (relD h))) (by simpa [t] using DF (-1) w),
    arEq (relD f0) (arSM _ (relF0 (relD h))) (DE n 1 w),
    arEq (arSM _ (arSub (relE1 f) (relF1 e))) (arSub (relT1 h) (relT0 h)) (by simpa [d, t] using EF n 0 w),
    arEq (arSM _ (arSub (relE0 f0) (relF0 e0))) (arSub (relT0 h) (relT1 h)) (by simpa [d, t] using FE n (-1) w),
    arEq (relE0 f) (relF1 e0) (FF (-1) 0 w),
    arEq (relE1 f0) (relF0 e) (EE n 0 1 w), ?_, ?_⟩
  · exact arEq (arSub (arAdd (arSub (relE1 (relE1 (relE1 e0))) (arSM _ (relE1 (relE1 (relE0 e)))))
      (arSM _ (relE1 (relE0 (relE1 e))))) (relE0 (relE1 (relE1 e)))) (arZero n) (SE n 0 (-1) w)
  · exact arEq (arSub (arAdd (arSub (relE0 (relE0 (relE0 e))) (arSM _ (relE0 (relE0 (relE1 e0)))))
      (arSM _ (relE0 (relE1 (relE0 e0))))) (relE1 (relE0 (relE0 e0)))) (arZero n) (SF n (-1) 0 w)


theorem infinite_aff (n : ℕ) (S : Finset (AffMod n)) :
    ∃ w : AffMod n, ∀ c : S → R, ∑ s : S, c s • (s : AffMod n) ≠ w := by
  classical
  let U := S.biUnion fun v => v.support
  let N := U.sup fun p => p.2.natAbs
  let p : Fin (n+1) × ℤ := (0, (N+1 : ℕ))
  have hp : p ∉ U := by
    intro h
    have hle : p.2.natAbs ≤ N := Finset.le_sup (f := fun p => p.2.natAbs) h
    simp [p] at hle
    omega
  refine ⟨Finsupp.single p 1, ?_⟩
  intro c h
  have hz (s : S) : (s : AffMod n) p = 0 := by
    apply Finsupp.notMem_support_iff.mp
    intro hs
    exact hp (Finset.mem_biUnion.mpr ⟨s, s.property, hs⟩)
  have h' := DFunLike.congr_fun h p
  simp [Finsupp.finsetSum_apply, Finsupp.smul_apply, hz] at h'

theorem t_inj : Function.Injective t := by
  intro a b h
  by_contra hab
  have hc := congrArg (fun v : R => v.coeff a) h
  simp [t, T_apply, Ne.symm hab] at hc

theorem weight_aff (n : ℕ) (μ m : ℤ) (v : AffMod n)
    (hK : affT1 n v = (T μ : R) • v) (hD : affD n v = (T m : R) • v) :
    (∃ k : Fin (n+1), (n : ℤ) - 2 * (k.val : ℤ) = μ ∧
          v = (v (k, m)) • affBasis n k m) ∨ v = 0 := by
  have h := rel_ex n (v : Fin (n+1) × ℤ → R)
  have hloc (k : Fin (n+1)) (j : ℤ) (hn : v (k,j) ≠ 0) :
      (n:ℤ)-2*(k.val:ℤ)=μ ∧ j=m := by
    have h1 := relT1 h k j
    have h2 := relD h k j
    rw [hK, Finsupp.smul_apply, K, ← h k j] at h1
    rw [hD, Finsupp.smul_apply, D, ← h k j] at h2
    exact ⟨(t_inj (mul_right_cancel₀ hn h1)).symm, (t_inj (mul_right_cancel₀ hn h2)).symm⟩
  by_cases hv : v = 0
  · exact Or.inr hv
  · left
    have hne : ∃ p, v p ≠ 0 := by
      by_contra! hh
      apply hv
      apply Finsupp.ext
      exact hh
    obtain ⟨⟨k,j⟩,hj⟩ := hne
    obtain ⟨hk,hj'⟩ := hloc k j hj
    subst j
    refine ⟨k,hk,?_⟩
    apply Finsupp.ext
    rintro ⟨l,i⟩
    by_cases he : (k,m) = (l,i)
    · cases he
      simp [affBasis]
    · rw [Finsupp.smul_apply, affBasis, Finsupp.single_apply, if_neg he, smul_zero]
      by_contra hn
      obtain ⟨hl,hi⟩ := hloc l i hn
      apply he
      apply Prod.ext
      · apply Fin.ext
        change k.val = l.val
        omega
      · exact hi.symm


theorem one_coeff (i : ℤ) : (1 : R).coeff i = if 0 = i then 1 else 0 := by
  rw [← T_zero, T_apply]

theorem reg0 : IsRegularAtZero (0 : R) := by
  intro k hk
  rfl

theorem reg1 : IsRegularAtZero (1 : R) := by
  intro k hk
  rw [one_coeff, if_neg (by omega)]

theorem ez0 : evalZero 0 = 0 := rfl
theorem ez1 : evalZero 1 = 1 := by simp [evalZero]

theorem eval_lattice (n : ℕ) (v : EvalMod n) (hv : InEvalLattice n v) :
    InEvalLattice n (evalKashiwaraE1 n v) ∧
    InEvalLattice n (evalKashiwaraF1 n v) ∧
    InEvalLattice n (evalKashiwaraE0 n v) ∧
    InEvalLattice n (evalKashiwaraF0 n v) := by
  have he : InEvalLattice n (evalKashiwaraE1 n v) := by
    intro k
    unfold evalKashiwaraE1
    split_ifs <;> first | exact hv _ | exact reg0
  have hf : InEvalLattice n (evalKashiwaraF1 n v) := by
    intro k
    unfold evalKashiwaraF1
    split_ifs <;> first | exact hv _ | exact reg0
  exact ⟨he,hf,hf,he⟩

theorem eval_basis_regular (n : ℕ) (k : Fin (n+1)) : InEvalLattice n (evalBasis n k) := by
  intro j
  unfold evalBasis
  split_ifs <;> first | exact reg0 | exact reg1

theorem eval_basis_projection (n : ℕ) (k : Fin (n+1)) :
    evalModQ n (evalBasis n k) = evalCrystalBasis n k := by
  funext j
  simp only [evalModQ, evalBasis, evalCrystalBasis]
  split_ifs <;> first | exact ez0 | exact ez1

theorem eval_basis_E (n : ℕ) (k : Fin (n+1)) :
    evalModQ n (evalKashiwaraE1 n (evalBasis n k)) =
      (evalCrystalE n true k).elim 0 (evalCrystalBasis n) := by
  funext j
  have hj := j.isLt
  have hk := k.isLt
  simp only [evalModQ, evalKashiwaraE1, evalBasis, evalCrystalE, if_true]
  split_ifs with h1 h2 h3 <;>
    simp only [Option.elim, evalCrystalBasis, Pi.zero_apply, ez0, ez1] <;>
    (try split_ifs) <;> simp only [Fin.ext_iff] at * <;> omega

theorem eval_basis_F (n : ℕ) (k : Fin (n+1)) :
    evalModQ n (evalKashiwaraF1 n (evalBasis n k)) =
      (evalCrystalF n true k).elim 0 (evalCrystalBasis n) := by
  funext j
  have hj := j.isLt
  have hk := k.isLt
  simp only [evalModQ, evalKashiwaraF1, evalBasis, evalCrystalF, if_true]
  split_ifs with h1 h2 h3 <;>
    simp only [Option.elim, evalCrystalBasis, Pi.zero_apply, ez0, ez1] <;>
    (try split_ifs) <;> simp only [Fin.ext_iff] at * <;> omega

theorem eval_inverse (n : ℕ) (i : Bool) (b b' : Fin (n+1)) :
    evalCrystalF n i b = some b' ↔ evalCrystalE n i b' = some b := by
  have hb := b.isLt
  have hb' := b'.isLt
  cases i <;> simp only [evalCrystalF, evalCrystalE, Bool.false_eq_true, if_false, if_true] <;>
    split_ifs <;> simp [Fin.ext_iff] <;> omega

theorem eval_inverse2 (n : ℕ) (b b' : Fin (n+1)) :
    evalCrystalF n false b = some b' ↔ evalCrystalF n true b' = some b :=
  eval_inverse n false b b'

theorem eval_weight (n : ℕ) (i : Bool) (b : Fin (n+1)) :
    (evalPhi n i b : ℤ) - (evalEps n i b : ℤ) = evalWt n i b := by
  have hb := b.isLt
  cases i <;> simp [evalPhi, evalEps, evalWt] <;> omega

theorem eval_level (n : ℕ) (b : Fin (n+1)) :
    evalEps n false b + evalEps n true b = n ∧
      evalPhi n false b + evalPhi n true b = n := by
  have hb := b.isLt
  simp [evalEps, evalPhi]
  omega

theorem eval_perfect (n : ℕ) (a : Fin (n+1)) :
    ∃! b : Fin (n+1), evalEps n false b = n-a.val ∧ evalEps n true b = a.val := by
  refine ⟨a, ?_, ?_⟩
  · simp [evalEps]
  · intro b h
    exact Fin.ext h.2


theorem reg_single (n : ℕ) (p : Fin (n+1) × ℤ) (c : R) (hc : IsRegularAtZero c) :
    InAffLattice n (Finsupp.single p c) := by
  intro r
  rw [Finsupp.single_apply]
  split_ifs <;> first | exact hc | exact reg0

theorem aff_reg_zero (n : ℕ) : InAffLattice n 0 := fun _ => reg0

theorem reg_sum {n : ℕ} (v : AffMod n) (f : (Fin (n+1) × ℤ) → R → AffMod n)
    (h : InAffLattice n v)
    (hf : ∀ p c, IsRegularAtZero c → InAffLattice n (f p c)) :
    InAffLattice n (v.sum f) := by
  intro p k hk
  rw [Finsupp.sum_apply, Finsupp.sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun r _ => hf r (v r) (h r) p k hk

theorem aff_lattice (n : ℕ) (v : AffMod n) (hv : InAffLattice n v) :
    InAffLattice n (affKashiwaraE1 n v) ∧
    InAffLattice n (affKashiwaraF1 n v) ∧
    InAffLattice n (affKashiwaraE0 n v) ∧
    InAffLattice n (affKashiwaraF0 n v) := by
  unfold affKashiwaraE1 affKashiwaraF1 affKashiwaraE0 affKashiwaraF0
  refine ⟨?_,?_,?_,?_⟩ <;>
    apply reg_sum _ _ hv <;>
    intro p c hc <;> split_ifs <;> first | exact reg_single _ _ _ hc | exact aff_reg_zero _

theorem mod_single (n : ℕ) (p : Fin (n+1) × ℤ) :
    affModQ n (Finsupp.single p (1 : R)) = affCrystalBasis n p := by
  funext r
  simp only [affModQ, Finsupp.single_apply, affCrystalBasis]
  by_cases he : p = r
  · subst r
    simp [ez1]
  · simp [he, Ne.symm he, ez0]

theorem mod_zero (n : ℕ) : affModQ n 0 = 0 := by
  funext r
  rfl

theorem aff_basis_E1 (n : ℕ) (p : Fin (n+1) × ℤ) :
    affModQ n (affKashiwaraE1 n (affBasis n p.1 p.2)) =
      (affCrystalE n true p).elim 0 (affCrystalBasis n) := by
  unfold affKashiwaraE1 affBasis
  rw [show (p.1,p.2) = p from rfl, Finsupp.sum_single_index]
  · unfold affCrystalE
    simp only [if_true]
    split_ifs <;> first | exact mod_single _ _ | exact mod_zero _
  · split_ifs <;> simp

theorem aff_basis_F1 (n : ℕ) (p : Fin (n+1) × ℤ) :
    affModQ n (affKashiwaraF1 n (affBasis n p.1 p.2)) =
      (affCrystalF n true p).elim 0 (affCrystalBasis n) := by
  unfold affKashiwaraF1 affBasis
  rw [show (p.1,p.2) = p from rfl, Finsupp.sum_single_index]
  · unfold affCrystalF
    simp only [if_true]
    split_ifs <;> first | exact mod_single _ _ | exact mod_zero _
  · split_ifs <;> simp

theorem aff_basis_E0 (n : ℕ) (p : Fin (n+1) × ℤ) :
    affModQ n (affKashiwaraE0 n (affBasis n p.1 p.2)) =
      (affCrystalE n false p).elim 0 (affCrystalBasis n) := by
  unfold affKashiwaraE0 affBasis
  rw [show (p.1,p.2) = p from rfl, Finsupp.sum_single_index]
  · unfold affCrystalE
    simp only [Bool.false_eq_true, if_false]
    split_ifs <;> first | exact mod_single _ _ | exact mod_zero _
  · split_ifs <;> simp

theorem aff_basis_F0 (n : ℕ) (p : Fin (n+1) × ℤ) :
    affModQ n (affKashiwaraF0 n (affBasis n p.1 p.2)) =
      (affCrystalF n false p).elim 0 (affCrystalBasis n) := by
  unfold affKashiwaraF0 affBasis
  rw [show (p.1,p.2) = p from rfl, Finsupp.sum_single_index]
  · unfold affCrystalF
    simp only [Bool.false_eq_true, if_false]
    split_ifs <;> first | exact mod_single _ _ | exact mod_zero _
  · split_ifs <;> simp

theorem aff_inverse (n : ℕ) (i : Bool) (p r : Fin (n+1) × ℤ) :
    affCrystalF n i p = some r ↔ affCrystalE n i r = some p := by
  rcases p with ⟨k,m⟩
  rcases r with ⟨l,j⟩
  have hk := k.isLt
  have hl := l.isLt
  cases i <;> simp only [affCrystalF, affCrystalE, Bool.false_eq_true, if_false, if_true] <;>
    split_ifs <;> simp [Fin.ext_iff] <;> omega

theorem aff_wt_true (n : ℕ) (p r : Fin (n+1) × ℤ)
    (h : affCrystalF n true p = some r) :
    affWt n r = ((affWt n p).1-2,(affWt n p).2) := by
  unfold affCrystalF at h
  simp only [if_true] at h
  split_ifs at h
  · injection h with he
    subst r
    simp [affWt]
    omega

theorem aff_wt_false (n : ℕ) (p r : Fin (n+1) × ℤ)
    (h : affCrystalF n false p = some r) :
    affWt n r = ((affWt n p).1+2,(affWt n p).2-1) := by
  unfold affCrystalF at h
  simp only [Bool.false_eq_true, if_false] at h
  split_ifs at h
  · injection h with he
    subst r
    simp [affWt]
    omega

theorem aff_cover (n : ℕ) (i : Bool) (p : Fin (n+1) × ℤ) :
    (affCrystalF n i p).map Prod.fst = evalCrystalF n i p.1 ∧
    (affCrystalE n i p).map Prod.fst = evalCrystalE n i p.1 := by
  cases i <;> simp [affCrystalF, affCrystalE, evalCrystalF, evalCrystalE]


abbrev Path (n : ℕ) := Relation.ReflTransGen (AffCrystalAdj n)

theorem adj_symm {n : ℕ} {p r : Fin (n+1) × ℤ} (h : AffCrystalAdj n p r) :
    AffCrystalAdj n r p := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,hi.symm⟩

theorem path_symm {n : ℕ} {p r : Fin (n+1) × ℤ} (h : Path n p r) : Path n r p := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hxy ih => exact ih.head (adj_symm hxy)

theorem path_horiz (n : ℕ) (m : ℤ) (a : ℕ) (ha : a < n+1) :
    Path n (0,m) (⟨a,ha⟩,m) := by
  induction a with
  | zero => exact Relation.ReflTransGen.refl
  | succ a ih =>
    refine (ih (by omega)).tail ?_
    refine ⟨true,Or.inl ?_⟩
    unfold affCrystalF
    simp only [if_true]
    rw [dif_pos (by exact ha)]

theorem path_step (n : ℕ) (hn : 1 ≤ n) (m : ℤ) :
    Path n (0,m) (0,m-1) := by
  have h : 1 < n+1 := by omega
  have hpath := path_horiz n m 1 h
  refine hpath.tail ⟨false,Or.inl ?_⟩
  unfold affCrystalF
  simp

theorem path_vert (n : ℕ) (hn : 1 ≤ n) (m : ℤ) : Path n (0,0) (0,m) := by
  induction m using Int.induction_on with
  | zero => exact Relation.ReflTransGen.refl
  | succ m ih =>
    have h := path_symm (path_step n hn ((m:ℤ)+1))
    have he : (m:ℤ)+1-1 = m := by omega
    rw [he] at h
    exact ih.trans h
  | pred m ih =>
    exact ih.trans (path_step n hn (-m))

theorem aff_connected (n : ℕ) :
    (∀ p r : Fin (n+1) × ℤ, Path n p r) ↔ 1 ≤ n := by
  constructor
  · intro h
    by_contra hn
    have he : n = 0 := by omega
    subst n
    have hnone (p r : Fin 1 × ℤ) : ¬ AffCrystalAdj 0 p r := by
      intro hpr
      obtain ⟨i,hi⟩ := hpr
      cases i <;> simp [affCrystalF] at hi
    have heq (p r : Fin 1 × ℤ) (hp : Path 0 p r) : p = r := by
      induction hp with
      | refl => rfl
      | tail _ hadj _ => exact (hnone _ _ hadj).elim
    have hh := heq (0,0) (0,1) (h (0,0) (0,1))
    have hh' := congrArg Prod.snd hh
    norm_num at hh'
  · intro hn p r
    have hpath (p : Fin (n+1) × ℤ) : Path n (0,0) p := by
      rcases p with ⟨⟨a,ha⟩,m⟩
      exact (path_vert n hn m).trans (path_horiz n m a ha)
    exact (path_symm (hpath p)).trans (hpath r)

end OMA.Aux_mo_145101

open OMA.S_mo_145101 OMA.Aux_mo_145101

theorem OMA.solution : type_of% @OMA.S_mo_145101.main := by
  refine ⟨eval_relations, ?_, ?_, ?_⟩
  · intro n
    refine ⟨eval_lattice n, ?_, eval_inverse n, eval_inverse2 n, eval_weight n, eval_level n, eval_perfect n⟩
    intro k
    exact ⟨eval_basis_regular n k, eval_basis_projection n k, eval_basis_E n k,
      eval_basis_F n k, eval_basis_F n k, eval_basis_E n k⟩
  · intro n
    exact ⟨aff_relations n, infinite_aff n, weight_aff n⟩
  · intro n
    refine ⟨aff_lattice n, ?_, aff_inverse n, aff_wt_true n, aff_wt_false n, aff_cover n, aff_connected n⟩
    intro p
    exact ⟨reg_single n p 1 reg1, mod_single n p, aff_basis_E1 n p, aff_basis_F1 n p,
      aff_basis_E0 n p, aff_basis_F0 n p⟩
