import OMAStatements.S_mo_265546
import Mathlib

/-!
`bitLen n ≤ k ↔ n < 2 ^ k` (strong induction) gives the binary-length facts. The polynomial
bounds are proved by induction on the code, with bounds of the shape `C * (|v| + 1) ^ D` closed
under sums, products, raising the degree and composition (`(X + 1) ^ e ≤ (A + 1) ^ e * L ^ (d * e)`
when `X ≤ A * L ^ d`). For bounded recursion, every intermediate value is bounded by the base
or the bound, and the time is at most the base time plus `bitLen y` times a per-level cost. The
hierarchy uses iterated smashes `P_{d+1} = P_d # x`, whose output length is at least
`bitLen x ^ (d + 1)`, on an input of length `C * 2 ^ d + 1`; `2 ^ n` has output length `n + 1`,
too large for any polynomial bound in `bitLen n`.
-/

open OMA.S_mo_265546 in
theorem OMA.solution : type_of% @OMA.S_mo_265546.main := by
  -- binary length
  have hlt : ∀ n k, bitLen n ≤ k ↔ n < 2 ^ k := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro k
      rcases n with _ | n
      · rw [bitLen.eq_1]
        exact ⟨fun _ => Nat.two_pow_pos k, fun _ => Nat.zero_le k⟩
      · rw [bitLen.eq_2]
        rcases k with _ | k
        · rw [pow_zero]
          omega
        · have := ih ((n + 1) / 2) (by omega) k
          rw [pow_succ]
          omega
  have hlt2 : ∀ n, n < 2 ^ bitLen n := fun n => (hlt n _).mp le_rfl
  have hmono : ∀ m n, m ≤ n → bitLen m ≤ bitLen n :=
    fun m n h => (hlt m _).mpr (lt_of_le_of_lt h (hlt2 n))
  have hodd : ∀ n, bitLen (2 * n + 1) = bitLen n + 1 := by
    intro n
    rw [bitLen.eq_2, show (2 * n + 1) / 2 = n by omega]
  have hpow : ∀ m, bitLen (2 ^ m) = m + 1 := by
    intro m
    have h1 := (hlt (2 ^ m) (m + 1)).mpr (by rw [pow_succ]; have := Nat.two_pow_pos m; omega)
    have h2 : ¬ bitLen (2 ^ m) ≤ m := fun h => lt_irrefl _ ((hlt _ _).mp h)
    omega
  have hsmash : ∀ x y, bitLen (smashHF x y) = bitLen x * bitLen y + 1 := fun x y => hpow _
  have hdouble : ∀ n, bitLen (2 * n) ≤ bitLen n + 1 :=
    fun n => (hlt _ _).mpr (by rw [pow_succ]; have := hlt2 n; omega)
  have hminle : ∀ a b : ℕ, Nat.min a b ≤ b := fun a b => Nat.min_le_right a b
  have hml : ∀ a b : ℕ, a ≤ Nat.max a b := fun a b => Nat.le_max_left a b
  have hmr : ∀ a b : ℕ, b ≤ Nat.max a b := fun a b => Nat.le_max_right a b
  -- tuples
  have hmaxle : ∀ k (v : Fin k → ℕ) (i : Fin k), v i ≤ maxNatTuple v := by
    intro k
    induction k with
    | zero => intro v i; exact i.elim0
    | succ k ih =>
      intro v i
      rw [maxNatTuple]
      rcases Nat.lt_or_ge i.1 k with h | h
      · exact le_trans (ih (fun j : Fin k => v ⟨j.1, Nat.lt_succ_of_lt j.2⟩) ⟨i.1, h⟩) (hml _ _)
      · have hi : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := i.2; show i.1 = k; omega)
        rw [hi]
        exact hmr _ _
  have hmaxlub : ∀ k (v : Fin k → ℕ) B, (∀ i, v i ≤ B) → maxNatTuple v ≤ B := by
    intro k
    induction k with
    | zero =>
      intro v B _
      rw [maxNatTuple]
      exact Nat.zero_le B
    | succ k ih =>
      intro v B h
      rw [maxNatTuple]
      exact Nat.max_le.mpr ⟨ih _ B (fun i => h _), h _⟩
  have hsum : ∀ k (v : Fin k → ℕ) B, (∀ i, v i ≤ B) → sumNatTuple v ≤ k * B := by
    intro k
    induction k with
    | zero =>
      intro v B _
      rw [sumNatTuple]
      omega
    | succ k ih =>
      intro v B h
      rw [sumNatTuple, Nat.succ_mul]
      have := ih (fun i : Fin k => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩) B (fun i => h _)
      have := h ⟨k, Nat.lt_succ_self k⟩
      omega
  have hMB : ∀ j (w : Fin j → ℕ) X, (∀ i, bitLen (w i) ≤ X) → maxBitLen w ≤ X :=
    fun j w X h => hmaxlub j _ X h
  have hMBi : ∀ j (w : Fin j → ℕ) i, bitLen (w i) ≤ maxBitLen w :=
    fun j w i => hmaxle j (fun i => bitLen (w i)) i
  have hMconst : ∀ x, maxBitLen (fun _ : Fin 1 => x) ≤ bitLen x :=
    fun x => hMB 1 _ _ (fun _ => le_rfl)
  -- bound calculus
  have bweak : ∀ X C1 C L D : ℕ, X ≤ C1 * L ^ D → C1 ≤ C → X ≤ C * L ^ D :=
    fun X C1 C L D h hC => le_trans h (Nat.mul_le_mul_right _ hC)
  have bdeg : ∀ X C L a b : ℕ, 1 ≤ L → a ≤ b → X ≤ C * L ^ a → X ≤ C * L ^ b :=
    fun X C L a b hL hab h => le_trans h (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL hab))
  have badd : ∀ X Y C1 C2 L D : ℕ, X ≤ C1 * L ^ D → Y ≤ C2 * L ^ D →
      X + Y ≤ (C1 + C2) * L ^ D :=
    fun X Y C1 C2 L D h1 h2 => by rw [Nat.add_mul]; exact Nat.add_le_add h1 h2
  have bmul : ∀ X Y C1 C2 L D1 D2 : ℕ, X ≤ C1 * L ^ D1 → Y ≤ C2 * L ^ D2 →
      X * Y ≤ (C1 * C2) * L ^ (D1 + D2) := by
    intro X Y C1 C2 L D1 D2 h1 h2
    calc X * Y ≤ (C1 * L ^ D1) * (C2 * L ^ D2) := Nat.mul_le_mul h1 h2
      _ = (C1 * C2) * L ^ (D1 + D2) := by rw [pow_add]; ring
  have bone : ∀ L D : ℕ, 1 ≤ L → 1 ≤ 1 * L ^ D :=
    fun L D hL => by rw [Nat.one_mul]; exact Nat.one_le_pow _ _ hL
  have bpow : ∀ X A L d e : ℕ, 1 ≤ L → X ≤ A * L ^ d →
      (X + 1) ^ e ≤ (A + 1) ^ e * L ^ (d * e) := by
    intro X A L d e hL h
    have h1 : 1 ≤ L ^ d := Nat.one_le_pow _ _ hL
    have h2 : X + 1 ≤ (A + 1) * L ^ d := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    calc (X + 1) ^ e ≤ ((A + 1) * L ^ d) ^ e := Nat.pow_le_pow_left h2 e
      _ = (A + 1) ^ e * L ^ (d * e) := by rw [mul_pow, pow_mul]
  -- polynomial bounds
  have H2 : ∀ (k : ℕ) (f : Cobham k), ∃ C : ℕ, ∀ v : Fin k → ℕ,
      bitLen (evalCobham f v) ≤ C * (maxBitLen v + 1) ^ lenDeg f ∧
      cobhamTime f v ≤ C * (maxBitLen v + 1) ^ timeDeg f := by
    intro k f
    induction f with
    | zero =>
      refine ⟨1, fun v => ⟨?_, ?_⟩⟩
      · show bitLen 0 ≤ 1 * (maxBitLen v + 1) ^ 0
        rw [bitLen.eq_1]
        exact Nat.zero_le _
      · exact bone _ _ (by omega)
    | s0 =>
      refine ⟨1, fun v => ⟨?_, ?_⟩⟩
      · show bitLen (2 * v 0) ≤ 1 * (maxBitLen v + 1) ^ 1
        have := hMBi 1 v 0
        have := hdouble (v 0)
        rw [Nat.one_mul, pow_one]
        omega
      · show bitLen (v 0) + 1 ≤ 1 * (maxBitLen v + 1) ^ 1
        have := hMBi 1 v 0
        rw [Nat.one_mul, pow_one]
        omega
    | s1 =>
      refine ⟨1, fun v => ⟨?_, ?_⟩⟩
      · show bitLen (2 * v 0 + 1) ≤ 1 * (maxBitLen v + 1) ^ 1
        have := hMBi 1 v 0
        rw [hodd, Nat.one_mul, pow_one]
        omega
      · show bitLen (v 0) + 1 ≤ 1 * (maxBitLen v + 1) ^ 1
        have := hMBi 1 v 0
        rw [Nat.one_mul, pow_one]
        omega
    | proj i =>
      refine ⟨1, fun v => ⟨?_, ?_⟩⟩
      · show bitLen (v i) ≤ 1 * (maxBitLen v + 1) ^ 1
        have := hMBi _ v i
        rw [Nat.one_mul, pow_one]
        omega
      · show bitLen (v i) + 1 ≤ 1 * (maxBitLen v + 1) ^ 1
        have := hMBi _ v i
        rw [Nat.one_mul, pow_one]
        omega
    | smash a b iha ihb =>
      obtain ⟨Ca, ha⟩ := iha
      obtain ⟨Cb, hb⟩ := ihb
      refine ⟨Ca * Cb + 1 + (Ca + Cb + (Ca + 1) * (Cb + 1)), fun v => ?_⟩
      obtain ⟨ha1, ha2⟩ := ha v
      obtain ⟨hb1, hb2⟩ := hb v
      have hL : 1 ≤ maxBitLen v + 1 := by omega
      show bitLen (smashHF (evalCobham a v) (evalCobham b v)) ≤
          _ * (maxBitLen v + 1) ^ (lenDeg a + lenDeg b) ∧
        cobhamTime a v + cobhamTime b v +
            (bitLen (evalCobham a v) + 1) * (bitLen (evalCobham b v) + 1) ≤
          _ * (maxBitLen v + 1) ^
            (Nat.max (Nat.max (timeDeg a) (timeDeg b)) (lenDeg a + lenDeg b))
      rw [hsmash]
      constructor
      · exact bweak _ _ _ _ _ (badd _ _ _ _ _ _ (bmul _ _ _ _ _ _ _ ha1 hb1) (bone _ _ hL))
          (by omega)
      · have hx : bitLen (evalCobham a v) + 1 ≤ (Ca + 1) * (maxBitLen v + 1) ^ lenDeg a :=
          badd _ _ _ _ _ _ ha1 (bone _ _ hL)
        have hy : bitLen (evalCobham b v) + 1 ≤ (Cb + 1) * (maxBitLen v + 1) ^ lenDeg b :=
          badd _ _ _ _ _ _ hb1 (bone _ _ hL)
        have hT1 : cobhamTime a v ≤ Ca * (maxBitLen v + 1) ^
            (Nat.max (Nat.max (timeDeg a) (timeDeg b)) (lenDeg a + lenDeg b)) :=
          bdeg _ _ _ _ _ hL (le_trans (hml _ _) (hml _ _)) ha2
        have hT2 : cobhamTime b v ≤ Cb * (maxBitLen v + 1) ^
            (Nat.max (Nat.max (timeDeg a) (timeDeg b)) (lenDeg a + lenDeg b)) :=
          bdeg _ _ _ _ _ hL (le_trans (hmr _ _) (hml _ _)) hb2
        have hT3 : (bitLen (evalCobham a v) + 1) * (bitLen (evalCobham b v) + 1) ≤
            ((Ca + 1) * (Cb + 1)) * (maxBitLen v + 1) ^
              (Nat.max (Nat.max (timeDeg a) (timeDeg b)) (lenDeg a + lenDeg b)) :=
          bdeg _ _ _ _ _ hL (hmr _ _) (bmul _ _ _ _ _ _ _ hx hy)
        exact bweak _ _ _ _ _ (badd _ _ _ _ _ _ (badd _ _ _ _ _ _ hT1 hT2) hT3) (by omega)
    | @comp k m g hs ihg ihs =>
      obtain ⟨Cg, hg⟩ := ihg
      choose Ch hCh using ihs
      refine ⟨Cg * (maxNatTuple Ch + 1) ^ lenDeg g +
        (m * maxNatTuple Ch + Cg * (maxNatTuple Ch + 1) ^ timeDeg g), fun v => ?_⟩
      have hL : 1 ≤ maxBitLen v + 1 := by omega
      have hw : maxBitLen (fun j => evalCobham (hs j) v) ≤
          maxNatTuple Ch * (maxBitLen v + 1) ^ maxNatTuple (fun j => lenDeg (hs j)) :=
        hMB _ _ _ (fun j => bweak _ _ _ _ _
          (bdeg _ _ _ _ _ hL (hmaxle _ (fun j => lenDeg (hs j)) j) (hCh j v).1) (hmaxle _ Ch j))
      show bitLen (evalCobham g (fun j => evalCobham (hs j) v)) ≤
          _ * (maxBitLen v + 1) ^ (lenDeg g * maxNatTuple (fun j => lenDeg (hs j))) ∧
        sumNatTuple (fun j => cobhamTime (hs j) v) +
            cobhamTime g (fun j => evalCobham (hs j) v) ≤
          _ * (maxBitLen v + 1) ^ (Nat.max (maxNatTuple (fun j => timeDeg (hs j)))
            (timeDeg g * maxNatTuple (fun j => lenDeg (hs j))))
      obtain ⟨hg1, hg2⟩ := hg (fun j => evalCobham (hs j) v)
      have hp1 := bpow _ _ _ _ (lenDeg g) hL hw
      have hp2 := bpow _ _ _ _ (timeDeg g) hL hw
      constructor
      · calc bitLen (evalCobham g (fun j => evalCobham (hs j) v))
            ≤ Cg * (maxBitLen (fun j => evalCobham (hs j) v) + 1) ^ lenDeg g := hg1
          _ ≤ Cg * ((maxNatTuple Ch + 1) ^ lenDeg g * (maxBitLen v + 1) ^
              (maxNatTuple (fun j => lenDeg (hs j)) * lenDeg g)) := Nat.mul_le_mul_left _ hp1
          _ = Cg * (maxNatTuple Ch + 1) ^ lenDeg g * (maxBitLen v + 1) ^
              (lenDeg g * maxNatTuple (fun j => lenDeg (hs j))) := by
            rw [Nat.mul_comm (maxNatTuple (fun j => lenDeg (hs j))) (lenDeg g)]
            ring
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      · have hs1 : sumNatTuple (fun j => cobhamTime (hs j) v) ≤
            (m * maxNatTuple Ch) * (maxBitLen v + 1) ^ maxNatTuple (fun j => timeDeg (hs j)) := by
          have := hsum m (fun j => cobhamTime (hs j) v)
            (maxNatTuple Ch * (maxBitLen v + 1) ^ maxNatTuple (fun j => timeDeg (hs j)))
            (fun j => bweak _ _ _ _ _ (bdeg _ _ _ _ _ hL (hmaxle _ (fun j => timeDeg (hs j)) j)
              (hCh j v).2) (hmaxle _ Ch j))
          rw [Nat.mul_assoc]
          exact this
        have hs2 : cobhamTime g (fun j => evalCobham (hs j) v) ≤
            (Cg * (maxNatTuple Ch + 1) ^ timeDeg g) *
              (maxBitLen v + 1) ^ (timeDeg g * maxNatTuple (fun j => lenDeg (hs j))) := by
          calc cobhamTime g (fun j => evalCobham (hs j) v)
              ≤ Cg * (maxBitLen (fun j => evalCobham (hs j) v) + 1) ^ timeDeg g := hg2
            _ ≤ Cg * ((maxNatTuple Ch + 1) ^ timeDeg g * (maxBitLen v + 1) ^
                (maxNatTuple (fun j => lenDeg (hs j)) * timeDeg g)) := Nat.mul_le_mul_left _ hp2
            _ = _ := by
              rw [Nat.mul_comm (maxNatTuple (fun j => lenDeg (hs j))) (timeDeg g)]
              ring
        exact bweak _ _ _ _ _ (badd _ _ _ _ _ _ (bdeg _ _ _ _ _ hL (hml _ _) hs1)
          (bdeg _ _ _ _ _ hL (hmr _ _) hs2)) (Nat.le_add_left _ _)
    | @brn k base step0 step1 bound ihb ih0 ih1 ihd =>
      obtain ⟨Cb, hb⟩ := ihb
      obtain ⟨C0, h0⟩ := ih0
      obtain ⟨C1, h1⟩ := ih1
      obtain ⟨Cd, hd⟩ := ihd
      refine ⟨Cb + Cd + ((C0 + C1) * (Cb + Cd + 1 + 1) ^ Nat.max (timeDeg step0) (timeDeg step1)
        + Cd + Cd + 1), fun v => ?_⟩
      have hy0 : bitLen (v ⟨k, Nat.lt_succ_self k⟩) ≤ maxBitLen v := hMBi _ v _
      have hu0 : maxBitLen (fun i : Fin k => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩) ≤ maxBitLen v :=
        hMB _ _ _ (fun i => hMBi _ v _)
      show bitLen (evalBrnRec (evalCobham base) (evalCobham step0) (evalCobham step1)
            (evalCobham bound) (fun i : Fin k => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
            (v ⟨k, Nat.lt_succ_self k⟩)) ≤
          _ * (maxBitLen v + 1) ^ Nat.max (lenDeg base) (lenDeg bound) ∧
        evalBrnTime (evalCobham base) (evalCobham step0) (evalCobham step1) (evalCobham bound)
            (cobhamTime base) (cobhamTime step0) (cobhamTime step1) (cobhamTime bound)
            (fun i : Fin k => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (v ⟨k, Nat.lt_succ_self k⟩) ≤
          _ * (maxBitLen v + 1) ^ Nat.max (timeDeg base) (Nat.max (timeDeg bound)
            (Nat.max (lenDeg bound) (Nat.max 1 (Nat.max (lenDeg base) (lenDeg bound)) *
              Nat.max (timeDeg step0) (timeDeg step1))) + 1)
      generalize (fun i : Fin k => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩) = u at hu0 ⊢
      generalize v ⟨k, Nat.lt_succ_self k⟩ = y at hy0 ⊢
      generalize maxBitLen v = m at hu0 hy0 ⊢
      generalize lenDeg base = lb at hb ⊢
      generalize lenDeg bound = ld at hd ⊢
      generalize timeDeg base = tb at hb ⊢
      generalize timeDeg bound = td at hd ⊢
      generalize timeDeg step0 = t0 at h0 ⊢
      generalize timeDeg step1 = t1 at h1 ⊢
      have h0S : t0 ≤ Nat.max t0 t1 := hml _ _
      have h1S : t1 ≤ Nat.max t0 t1 := hmr _ _
      generalize Nat.max t0 t1 = dS at h0S h1S ⊢
      have hdO1 : 1 ≤ Nat.max 1 (Nat.max lb ld) := hml _ _
      have hdOl : Nat.max lb ld ≤ Nat.max 1 (Nat.max lb ld) := hmr _ _
      generalize Nat.max 1 (Nat.max lb ld) = dO at hdO1 hdOl ⊢
      have hlbM : lb ≤ Nat.max lb ld := hml _ _
      have hldM : ld ≤ Nat.max lb ld := hmr _ _
      generalize Nat.max lb ld = lM at hlbM hldM hdOl ⊢
      have hE1 : td ≤ Nat.max td (Nat.max ld (dO * dS)) := hml _ _
      have hE2 : ld ≤ Nat.max td (Nat.max ld (dO * dS)) := le_trans (hml _ _) (hmr _ _)
      have hE3 : dO * dS ≤ Nat.max td (Nat.max ld (dO * dS)) := le_trans (hmr _ _) (hmr _ _)
      generalize Nat.max td (Nat.max ld (dO * dS)) = E at hE1 hE2 hE3 ⊢
      have hT1 : tb ≤ Nat.max tb (E + 1) := hml _ _
      have hT2 : E + 1 ≤ Nat.max tb (E + 1) := hmr _ _
      generalize Nat.max tb (E + 1) = T at hT1 hT2 ⊢
      have hL : 1 ≤ m + 1 := by omega
      have hB0 : bitLen (evalCobham base u) ≤ Cb * (m + 1) ^ lb ∧
          cobhamTime base u ≤ Cb * (m + 1) ^ tb := by
        obtain ⟨e1, e2⟩ := hb u
        exact ⟨le_trans e1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)),
          le_trans e2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))⟩
      have hBD : ∀ w : Fin (k + 1) → ℕ, (∀ i, bitLen (w i) ≤ m) →
          bitLen (evalCobham bound w) ≤ Cd * (m + 1) ^ ld ∧
          cobhamTime bound w ≤ Cd * (m + 1) ^ td := by
        intro w hw
        have hmw := hMB _ w m hw
        obtain ⟨e1, e2⟩ := hd w
        exact ⟨le_trans e1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)),
          le_trans e2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))⟩
      have hrec : ∀ y', y' ≤ y → bitLen (evalBrnRec (evalCobham base) (evalCobham step0)
          (evalCobham step1) (evalCobham bound) u y') ≤ (Cb + Cd) * (m + 1) ^ lM := by
        intro y' hy'
        rcases y' with _ | y'
        · rw [evalBrnRec.eq_1]
          exact bweak _ _ _ _ _ (bdeg _ _ _ _ _ hL hlbM hB0.1) (Nat.le_add_right _ _)
        · rw [evalBrnRec.eq_2]
          refine le_trans (hmono _ _ (hminle _ _)) ?_
          refine bweak _ _ _ _ _ (bdeg _ _ _ _ _ hL hldM (hBD _ ?_).1) (Nat.le_add_left _ _)
          intro i
          by_cases h : i.1 < k
          · simp only [dif_pos h]
            exact le_trans (hMBi _ u _) hu0
          · simp only [dif_neg h]
            exact le_trans (hmono _ _ hy') hy0
      have hmle : m ≤ (Cb + Cd + 1) * (m + 1) ^ dO := by
        have a1 : m + 1 ≤ (m + 1) ^ dO := by
          calc m + 1 = (m + 1) ^ 1 := (pow_one _).symm
            _ ≤ (m + 1) ^ dO := Nat.pow_le_pow_right hL hdO1
        have a2 : (m + 1) ^ dO ≤ (Cb + Cd + 1) * (m + 1) ^ dO := Nat.le_mul_of_pos_left _ (by omega)
        omega
      have hST : ∀ w : Fin (k + 2) → ℕ, (∀ i, bitLen (w i) ≤ (Cb + Cd + 1) * (m + 1) ^ dO) →
          cobhamTime step0 w ≤ ((C0 + C1) * (Cb + Cd + 1 + 1) ^ dS) * (m + 1) ^ (dO * dS) ∧
          cobhamTime step1 w ≤ ((C0 + C1) * (Cb + Cd + 1 + 1) ^ dS) * (m + 1) ^ (dO * dS) := by
        intro w hw
        have hmw := hMB _ w _ hw
        have key : ∀ t, t ≤ dS → (maxBitLen w + 1) ^ t ≤
            (Cb + Cd + 1 + 1) ^ dS * (m + 1) ^ (dO * dS) := by
          intro t ht
          calc (maxBitLen w + 1) ^ t ≤ (maxBitLen w + 1) ^ dS := Nat.pow_le_pow_right (by omega) ht
            _ ≤ _ := bpow _ _ _ _ _ hL hmw
        refine ⟨le_trans (h0 w).2 ?_, le_trans (h1 w).2 ?_⟩
        · calc C0 * (maxBitLen w + 1) ^ t0
              ≤ C0 * ((Cb + Cd + 1 + 1) ^ dS * (m + 1) ^ (dO * dS)) :=
                Nat.mul_le_mul_left _ (key _ h0S)
            _ ≤ _ := by
              rw [← Nat.mul_assoc]
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
        · calc C1 * (maxBitLen w + 1) ^ t1
              ≤ C1 * ((Cb + Cd + 1 + 1) ^ dS * (m + 1) ^ (dO * dS)) :=
                Nat.mul_le_mul_left _ (key _ h1S)
            _ ≤ _ := by
              rw [← Nat.mul_assoc]
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
      have hlevel : ∀ S TB BL : ℕ,
          S ≤ ((C0 + C1) * (Cb + Cd + 1 + 1) ^ dS) * (m + 1) ^ (dO * dS) →
          TB ≤ Cd * (m + 1) ^ td → BL ≤ Cd * (m + 1) ^ ld →
          S + TB + BL + 1 ≤ ((C0 + C1) * (Cb + Cd + 1 + 1) ^ dS + Cd + Cd + 1) * (m + 1) ^ E := by
        intro S TB BL hS hTB hBL
        exact badd _ _ _ _ _ _ (badd _ _ _ _ _ _ (badd _ _ _ _ _ _ (bdeg _ _ _ _ _ hL hE3 hS)
          (bdeg _ _ _ _ _ hL hE1 hTB)) (bdeg _ _ _ _ _ hL hE2 hBL)) (bone _ _ hL)
      have hstepArg : ∀ y', y' + 1 ≤ y → ∀ i : Fin (k + 2),
          bitLen (if h : i.1 < k then u ⟨i.1, h⟩ else if i.1 = k then y' + 1 else
            evalBrnRec (evalCobham base) (evalCobham step0) (evalCobham step1) (evalCobham bound)
              u ((y' + 1) / 2)) ≤ (Cb + Cd + 1) * (m + 1) ^ dO := by
        intro y' hy' i
        by_cases h1 : i.1 < k
        · rw [dif_pos h1]
          exact le_trans (le_trans (hMBi _ u _) hu0) hmle
        · rw [dif_neg h1]
          by_cases h2 : i.1 = k
          · rw [if_pos h2]
            exact le_trans (le_trans (hmono _ _ hy') hy0) hmle
          · rw [if_neg h2]
            exact bweak _ _ _ _ _ (bdeg _ _ _ _ _ hL hdOl (hrec _ (by omega)))
              (Nat.le_add_right _ _)
      have hbdArg : ∀ y', y' + 1 ≤ y → ∀ i : Fin (k + 1),
          bitLen (if h : i.1 < k then u ⟨i.1, h⟩ else y' + 1) ≤ m := by
        intro y' hy' i
        by_cases h : i.1 < k
        · rw [dif_pos h]
          exact le_trans (hMBi _ u _) hu0
        · rw [dif_neg h]
          exact le_trans (hmono _ _ hy') hy0
      have htime : ∀ y', y' ≤ y → evalBrnTime (evalCobham base) (evalCobham step0)
          (evalCobham step1) (evalCobham bound) (cobhamTime base) (cobhamTime step0)
          (cobhamTime step1) (cobhamTime bound) u y' ≤ cobhamTime base u + bitLen y' *
            (((C0 + C1) * (Cb + Cd + 1 + 1) ^ dS + Cd + Cd + 1) * (m + 1) ^ E) := by
        intro y'
        induction y' using Nat.strong_induction_on with
        | _ y' ih =>
          intro hy'
          rcases y' with _ | y'
          · rw [evalBrnTime.eq_1, bitLen.eq_1, Nat.zero_mul, Nat.add_zero]
          · rw [evalBrnTime.eq_2]
            have hprev := ih ((y' + 1) / 2) (by omega) (by omega)
            have hlev := hlevel _ _ _ le_rfl le_rfl le_rfl
            rw [bitLen.eq_2 y', Nat.add_mul, Nat.one_mul]
            split_ifs with hpar
            · refine le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
                (Nat.add_le_add hprev (hST _ (hstepArg y' hy')).1) (hBD _ (hbdArg y' hy')).2)
                (hBD _ (hbdArg y' hy')).1) 1) ?_
              omega
            · refine le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
                (Nat.add_le_add hprev (hST _ (hstepArg y' hy')).2) (hBD _ (hbdArg y' hy')).2)
                (hBD _ (hbdArg y' hy')).1) 1) ?_
              omega
      constructor
      · exact bweak _ _ _ _ _ (hrec y le_rfl) (Nat.le_add_right _ _)
      · have ht := htime y le_rfl
        have hy1 : bitLen y * (((C0 + C1) * (Cb + Cd + 1 + 1) ^ dS + Cd + Cd + 1) * (m + 1) ^ E) ≤
            ((C0 + C1) * (Cb + Cd + 1 + 1) ^ dS + Cd + Cd + 1) * (m + 1) ^ (E + 1) := by
          calc bitLen y * (((C0 + C1) * (Cb + Cd + 1 + 1) ^ dS + Cd + Cd + 1) * (m + 1) ^ E)
              ≤ (m + 1) * (((C0 + C1) * (Cb + Cd + 1 + 1) ^ dS + Cd + Cd + 1) * (m + 1) ^ E) :=
                Nat.mul_le_mul_right _ (by omega)
            _ = ((C0 + C1) * (Cb + Cd + 1 + 1) ^ dS + Cd + Cd + 1) * (m + 1) ^ (E + 1) := by ring
        exact le_trans ht (bweak _ _ _ _ _ (badd _ _ _ _ _ _ (bdeg _ _ _ _ _ hL hT1 hB0.2)
          (bdeg _ _ _ _ _ hL hT2 hy1)) (by omega))
  refine ⟨⟨hlt2, hmono, hodd, hsmash⟩, H2, ?_, ?_⟩
  -- hierarchy
  · intro d
    let P : ℕ → Cobham 1 := fun d =>
      @Nat.rec (fun _ => Cobham 1) (Cobham.proj 0) (fun _ Q => Cobham.smash Q (Cobham.proj 0)) d
    have hPdeg : ∀ d, lenDeg (P d) = d + 1 := by
      intro d
      induction d with
      | zero => rfl
      | succ d ih =>
        show lenDeg (P d) + 1 = d + 1 + 1
        rw [ih]
    have hPval : ∀ d x, bitLen x ^ (d + 1) ≤ bitLen (evalCobham (P d) (fun _ => x)) := by
      intro d x
      induction d with
      | zero =>
        show bitLen x ^ (0 + 1) ≤ bitLen x
        rw [Nat.zero_add, pow_one]
      | succ d ih =>
        show bitLen x ^ (d + 1 + 1) ≤ bitLen (smashHF (evalCobham (P d) (fun _ => x)) x)
        rw [hsmash, pow_succ]
        exact Nat.le_succ_of_le (Nat.mul_le_mul_right _ ih)
    refine ⟨P d, hPdeg d, fun f hf => ?_⟩
    obtain ⟨C, hC⟩ := H2 1 f
    refine ⟨2 ^ (C * 2 ^ d), ?_⟩
    have hbx : bitLen (2 ^ (C * 2 ^ d)) = C * 2 ^ d + 1 := hpow _
    have h1 := (hC (fun _ => 2 ^ (C * 2 ^ d))).1
    have h2 := hMconst (2 ^ (C * 2 ^ d))
    have h3 := hPval d (2 ^ (C * 2 ^ d))
    rw [hbx] at h2 h3
    obtain ⟨N, hN⟩ : ∃ N, N = C * 2 ^ d + 1 := ⟨_, rfl⟩
    rw [← hN] at h2 h3
    have h4 : (maxBitLen (fun _ : Fin 1 => 2 ^ (C * 2 ^ d)) + 1) ^ lenDeg f ≤ (N + 1) ^ d :=
      le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) hf)
    have h5 : (N + 1) ^ d ≤ 2 ^ d * N ^ d := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (by omega) d
    have h6 : C * 2 ^ d < N := by omega
    have h7 : 1 ≤ N ^ d := Nat.one_le_pow _ _ (by omega)
    have h8 : C * (2 ^ d * N ^ d) < N ^ (d + 1) := by
      rw [pow_succ, ← Nat.mul_assoc]
      nlinarith
    calc bitLen (evalCobham f (fun _ => 2 ^ (C * 2 ^ d)))
        ≤ C * (maxBitLen (fun _ : Fin 1 => 2 ^ (C * 2 ^ d)) + 1) ^ lenDeg f := h1
      _ ≤ C * (2 ^ d * N ^ d) := Nat.mul_le_mul_left _ (le_trans h4 h5)
      _ < N ^ (d + 1) := h8
      _ ≤ _ := h3
  -- no exponential
  · rintro ⟨f, hf⟩
    obtain ⟨C, hC⟩ := H2 1 f
    obtain ⟨q, hq⟩ : ∃ q, q = C + 2 * lenDeg f + 3 := ⟨_, rfl⟩
    have hs1 : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self
    have hss : C + (q + q + 1) * lenDeg f ≤ 2 ^ (q + q) := by
      rw [pow_add]
      subst hq
      nlinarith [Nat.mul_le_mul hs1 hs1, Nat.zero_le (C * lenDeg f), Nat.zero_le (C * C)]
    have hge : 2 ≤ 2 ^ (q + q) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (q + q) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hr2 : 2 ^ (q + q) + 2 ≤ 2 ^ (q + q + 1) := by
      rw [pow_succ]
      omega
    have h := (hC (fun _ => 2 ^ (2 ^ (q + q)))).1
    rw [hf, hpow] at h
    have hm := hMconst (2 ^ (2 ^ (q + q)))
    rw [hpow] at hm
    have h2 : (maxBitLen (fun _ : Fin 1 => 2 ^ (2 ^ (q + q))) + 1) ^ lenDeg f ≤
        2 ^ ((q + q + 1) * lenDeg f) := by
      calc _ ≤ (2 ^ (q + q + 1)) ^ lenDeg f := Nat.pow_le_pow_left (by omega) _
        _ = _ := by rw [← pow_mul]
    have h3 : C ≤ 2 ^ C := le_of_lt Nat.lt_two_pow_self
    have h4 : C * 2 ^ ((q + q + 1) * lenDeg f) ≤ 2 ^ (2 ^ (q + q)) := by
      calc C * 2 ^ ((q + q + 1) * lenDeg f) ≤ 2 ^ C * 2 ^ ((q + q + 1) * lenDeg f) :=
            Nat.mul_le_mul_right _ h3
        _ = 2 ^ (C + (q + q + 1) * lenDeg f) := by rw [pow_add]
        _ ≤ 2 ^ (2 ^ (q + q)) := Nat.pow_le_pow_right (by norm_num) hss
    have h5 := le_trans h (Nat.mul_le_mul_left C h2)
    omega
