import OMAStatements.S_mo_265546
import Mathlib

open OMA.S_mo_265546

namespace OMA.P_mo_265546

lemma size_eq (n : Nat) : bitLen n = n.size := by
  induction n using Nat.binaryRec' with
  | zero => simp [bitLen]
  | bit b n h ih =>
    have hn : Nat.bit b n ≠ 0 := Nat.bit_ne_zero_iff.mpr h
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [Nat.size_bit hn, ← ih]
    have hd : (m + 1) / 2 = n := by change m.succ / 2 = n; rw [← hm, Nat.bit_div_two]
    rw [hm, bitLen, hd]

lemma len_mono {a b : Nat} (h : a ≤ b) : bitLen a ≤ bitLen b := by
  simpa only [size_eq] using Nat.size_le_size h

lemma max_iff {k : Nat} (v : Fin k → Nat) (n : Nat) :
    maxNatTuple v ≤ n ↔ ∀ i, v i ≤ n := by
  induction k with
  | zero => simp [maxNatTuple]
  | succ k ih =>
    rw [maxNatTuple, max_le_iff, ih, Fin.forall_iff_castSucc]
    exact and_comm

lemma sum_le {k : Nat} (v : Fin k → Nat) (n : Nat) (h : ∀ i, v i ≤ n) :
    sumNatTuple v ≤ k * n := by
  induction k with
  | zero => simp [sumNatTuple]
  | succ k ih =>
    rw [sumNatTuple, Nat.succ_mul]
    exact Nat.add_le_add (ih _ (fun i => h i.castSucc)) (h (Fin.last k))

def Small {k : Nat} (v : Fin k → Nat) (n : Nat) : Prop := ∀ i, bitLen (v i) ≤ n

def Poly {k : Nat} (d : Nat) (f : (Fin k → Nat) → Nat) : Prop :=
  ∃ C, ∀ n, 1 ≤ n → ∀ v, Small v n → f v ≤ C * n ^ d

lemma raise_pow {n d e : Nat} (hn : 1 ≤ n) (h : d ≤ e) (C : Nat) :
    C * n ^ d ≤ C * n ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn h)

lemma lift_pow {x C n d e : Nat} (h : x ≤ C * n ^ d) :
    x ^ e ≤ C ^ e * n ^ (e * d) := by
  simpa only [mul_pow, pow_mul, Nat.mul_comm e d] using Nat.pow_le_pow_left h e

lemma uniform {k m : Nat} (d : Fin m → Nat) (f : Fin m → (Fin k → Nat) → Nat)
    (h : ∀ i, Poly (d i) (f i)) :
    ∃ C, ∀ n, 1 ≤ n → ∀ v, Small v n →
      ∀ i, f i v ≤ C * n ^ maxNatTuple d := by
  choose C hC using h
  refine ⟨maxNatTuple C + 1, fun n hn v hv i => ?_⟩
  have hC' := (max_iff C _).mp (le_refl _) i
  have hd := (max_iff d _).mp (le_refl _) i
  exact (hC i n hn v hv).trans ((raise_pow hn hd _).trans (Nat.mul_le_mul_right _ (by omega)))

lemma len_aux {k : Nat} {base : (Fin k → Nat) → Nat} {s t : (Fin (k + 2) → Nat) → Nat}
    {b : (Fin (k + 1) → Nat) → Nat} {u : Fin k → Nat} {n A B da db : Nat}
    (ha : bitLen (base u) ≤ A * n ^ da)
    (hb : ∀ v, Small v n → bitLen (b v) ≤ B * n ^ db)
    (hn : 1 ≤ n) (hu : Small u n) (y : Nat) (hy : bitLen y ≤ n) :
    bitLen (evalBrnRec base s t b u y) ≤ (A + B) * n ^ max da db := by
  rw [Nat.add_mul]
  cases y with
  | zero =>
    rw [evalBrnRec]
    exact (ha.trans (raise_pow hn (le_max_left _ _) _)).trans (Nat.le_add_right ..)
  | succ y =>
    rw [evalBrnRec]
    refine (len_mono (Nat.min_le_right ..)).trans ((hb _ (fun i => ?_)).trans
      ((raise_pow hn (le_max_right _ _) _).trans (Nat.le_add_left ..)))
    split
    · exact hu _
    · exact hy

lemma brn_poly {k : Nat} {base : (Fin k → Nat) → Nat} {s t : (Fin (k + 2) → Nat) → Nat}
    {b : (Fin (k + 1) → Nat) → Nat} {tb : (Fin k → Nat) → Nat} {ts tt : (Fin (k + 2) → Nat) → Nat}
    {tc : (Fin (k + 1) → Nat) → Nat} {da db ta tcD tsD ttD : Nat}
    (ha : Poly da (fun v => bitLen (base v))) (hb : Poly db (fun v => bitLen (b v)))
    (hta : Poly ta tb) (htc : Poly tcD tc) (hts : Poly tsD ts) (htt : Poly ttD tt) :
    Poly (max da db) (fun v => bitLen (evalBrnRec base s t b
      (fun i : Fin k => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (v ⟨k, Nat.lt_succ_self k⟩))) ∧
    Poly (max ta (max tcD (max db (max 1 (max da db) * max tsD ttD)) + 1))
      (fun v => evalBrnTime base s t b tb ts tt tc
        (fun i : Fin k => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (v ⟨k, Nat.lt_succ_self k⟩)) := by
  obtain ⟨A, hA⟩ := ha
  obtain ⟨B, hB⟩ := hb
  obtain ⟨U, hU⟩ := hta
  obtain ⟨V, hV⟩ := htc
  obtain ⟨S, hS⟩ := hts
  obtain ⟨T, hT⟩ := htt
  refine ⟨⟨A+B, fun n hn v hv => len_aux (hA n hn _ (fun i => hv _))
    (hB n hn) hn (fun i => hv _) _ (hv _)⟩, ?_⟩
  let D := max 1 (max da db)
  let E := max tcD (max db (D * max tsD ttD))
  let K := S * (A+B+1)^tsD + T * (A+B+1)^ttD + V + B + 1
  refine ⟨U + K, fun n hn v hv => ?_⟩
  let u : Fin k → Nat := fun i => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩
  have hu : Small u n := fun i => hv _
  have hlen := len_aux (s := s) (t := t) (hA n hn u hu) (hB n hn) hn hu
  have recBound (y : Nat) (hy : bitLen y ≤ n) :
      evalBrnTime base s t b tb ts tt tc u y ≤ U*n^ta + bitLen y*(K*n^E) := by
    induction y using Nat.strong_induction_on with
    | h y ih =>
      cases y with
      | zero => simpa [evalBrnTime, bitLen] using hU n hn u hu
      | succ y =>
        let z := (y+1)/2
        have hz : bitLen z ≤ n := (len_mono (by dsimp [z]; omega)).trans hy
        have hr := ih z (by dsimp [z]; omega) hz
        let w : Fin (k+2) → Nat := fun i =>
          if h : i.val < k then u ⟨i.val,h⟩ else
            if i.val = k then y+1 else evalBrnRec base s t b u z
        let q : Fin (k+1) → Nat := fun i => if h : i.val < k then u ⟨i.val,h⟩ else y+1
        have hq : Small q n := fun i => by dsimp [q]; split <;> first | exact hu _ | exact hy
        have he : n ≤ (A+B+1)*n^D := by
          have h := raise_pow hn (show 1 ≤ D from le_max_left ..) (A+B+1)
          have h' : n ≤ (A+B+1)*n := by
            simp only [Nat.add_mul, one_mul]
            omega
          exact h'.trans (by simpa only [pow_one] using h)
        have hw : Small w ((A+B+1)*n^D) := fun i => by
          dsimp [w]
          split
          · exact (hu _).trans he
          split
          · exact hy.trans he
          · exact (hlen z hz).trans ((raise_pow hn (le_max_right 1 _) _).trans
              (Nat.mul_le_mul_right _ (by omega)))
        have hs := (hS _ (hn.trans he) w hw).trans (Nat.mul_le_mul_left S (lift_pow le_rfl))
        have ht := (hT _ (hn.trans he) w hw).trans (Nat.mul_le_mul_left T (lift_pow le_rfl))
        rw [← Nat.mul_assoc] at hs ht
        have heS : tsD * D ≤ E := by
          rw [Nat.mul_comm tsD D]
          exact (Nat.mul_le_mul_left D (le_max_left ..)).trans ((le_max_right db _).trans (le_max_right tcD _))
        have heT : ttD * D ≤ E := by
          rw [Nat.mul_comm ttD D]
          exact (Nat.mul_le_mul_left D (le_max_right ..)).trans ((le_max_right db _).trans (le_max_right tcD _))
        have hs' := hs.trans (raise_pow hn heS _)
        have ht' := ht.trans (raise_pow hn heT _)
        have hc := (hV n hn q hq).trans (raise_pow hn (show tcD ≤ E from le_max_left ..) _)
        have hb' := (hB n hn q hq).trans
          (raise_pow hn (show db ≤ E from (le_max_left db _).trans (le_max_right tcD _)) _)
        change bitLen (b q) ≤ _ at hb'
        have hp := Nat.pow_pos (show 0 < n by omega) (n := E)
        rw [evalBrnTime, bitLen, Nat.add_mul, one_mul]
        change evalBrnTime base s t b tb ts tt tc u z +
          (if (y+1)%2 = 0 then ts w else tt w) + tc q + bitLen (b q) + 1 ≤
          U*n^ta + (bitLen z*(K*n^E) + K*n^E)
        simp only [K, Nat.add_mul, one_mul]
        simp only [K, Nat.add_mul, one_mul] at hr
        split <;> omega
  have h := recBound (v ⟨k, Nat.lt_succ_self k⟩) (hv _)
  refine h.trans ((Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ (hv ⟨k, Nat.lt_succ_self k⟩))).trans ?_)
  rw [show n * (K * n ^ E) = K * n ^ (E+1) by rw [pow_succ]; ac_rfl]
  conv_rhs => rw [Nat.add_mul]
  exact Nat.add_le_add (raise_pow hn (le_max_left ..) _) (raise_pow hn (le_max_right ..) _)

lemma odd_len (n : Nat) : bitLen (2*n+1) = bitLen n+1 := by
  have h : Nat.bit true n = 2*n+1 := Nat.bit_val true n
  rw [← h, size_eq, Nat.size_bit (Nat.bit_ne_zero_iff.mpr (fun _ => rfl)), ← size_eq]

lemma power_len (n : Nat) : bitLen (2^n) = n+1 := by rw [size_eq, Nat.size_pow]

set_option maxHeartbeats 0 in
lemma all_poly {k : Nat} (f : Cobham k) :
    Poly (lenDeg f) (fun v => bitLen (evalCobham f v)) ∧ Poly (timeDeg f) (cobhamTime f) := by
  induction f with
  | zero => exact ⟨⟨1, by simp [evalCobham, lenDeg, bitLen]⟩, ⟨1, by simp [cobhamTime, timeDeg]⟩⟩
  | s0 =>
    refine ⟨⟨2, fun n hn v hv => ?_⟩, ⟨2, fun n hn v hv => ?_⟩⟩
    · simp only [lenDeg, evalCobham, pow_one]
      have h := len_mono (show 2*v 0 ≤ 2*v 0+1 by omega)
      rw [odd_len] at h
      exact h.trans (by have := hv 0; omega)
    · simpa [timeDeg, cobhamTime] using (show bitLen (v 0)+1 ≤ 2*n by have := hv 0; omega)
  | s1 =>
    refine ⟨⟨2, fun n hn v hv => ?_⟩, ⟨2, fun n hn v hv => ?_⟩⟩ <;>
      simp only [lenDeg, timeDeg, evalCobham, cobhamTime, pow_one]
    · change bitLen (2*v 0+1) ≤ 2*n
      rw [odd_len]
      have := hv 0
      omega
    · change bitLen (v 0)+1 ≤ 2*n
      have := hv 0
      omega
  | proj i =>
    refine ⟨⟨1, fun n hn v hv => by simpa [lenDeg, evalCobham] using hv i⟩,
      ⟨2, fun n hn v hv => by simp [timeDeg, cobhamTime]; have := hv i; omega⟩⟩
  | smash a b ia ib =>
    obtain ⟨⟨A,hA⟩,⟨U,hU⟩⟩ := ia
    obtain ⟨⟨B,hB⟩,⟨V,hV⟩⟩ := ib
    refine ⟨⟨(A+1)*(B+1), fun n hn v hv => ?_⟩,
      ⟨U+V+(A+1)*(B+1), fun n hn v hv => ?_⟩⟩
    all_goals
        have ha : bitLen (evalCobham a v)+1 ≤ (A+1)*n^lenDeg a :=
          by rw [Nat.add_mul, one_mul]; have hlim : bitLen (evalCobham a v) ≤ A*n^lenDeg a := hA n hn v hv; have := Nat.pow_pos (show 0<n by omega) (n := lenDeg a); omega
        have hb : bitLen (evalCobham b v)+1 ≤ (B+1)*n^lenDeg b :=
          by rw [Nat.add_mul, one_mul]; have hlim : bitLen (evalCobham b v) ≤ B*n^lenDeg b := hB n hn v hv; have := Nat.pow_pos (show 0<n by omega) (n := lenDeg b); omega
        have h := Nat.mul_le_mul ha hb
        rw [show (A+1)*n^lenDeg a*((B+1)*n^lenDeg b) = (A+1)*(B+1)*n^(lenDeg a+lenDeg b) by
          rw [pow_add]; ac_rfl] at h
    · simp only [lenDeg, evalCobham, smashHF, power_len]
      refine le_trans ?_ h
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega
    · rw [cobhamTime, timeDeg]
      conv_rhs => rw [Nat.add_mul, Nat.add_mul]
      exact Nat.add_le_add (Nat.add_le_add
        ((hU n hn v hv).trans (raise_pow hn ((le_max_left ..).trans (le_max_left ..)) _))
        ((hV n hn v hv).trans (raise_pow hn ((le_max_right ..).trans (le_max_left ..)) _)))
        (h.trans (raise_pow hn (le_max_right ..) _))
  | @comp k m g hs ig ih =>
    obtain ⟨⟨A,hA⟩,⟨U,hU⟩⟩ := ig
    obtain ⟨C,hC⟩ := uniform (fun j => lenDeg (hs j)) _ (fun j => (ih j).1)
    obtain ⟨T,hT⟩ := uniform (fun j => timeDeg (hs j)) _ (fun j => (ih j).2)
    let L := maxNatTuple (fun j => lenDeg (hs j))
    let M := maxNatTuple (fun j => timeDeg (hs j))
    refine ⟨⟨A*(C+1)^lenDeg g, fun n hn v hv => ?_⟩,
      ⟨m*T+U*(C+1)^timeDeg g, fun n hn v hv => ?_⟩⟩
    all_goals
        have hpos : 0 < n := by omega
        have hN : 1 ≤ (C+1)*n^L := by
          have h : 0 < (C+1)*n^L := by positivity
          omega
        have hw : Small (fun j => evalCobham (hs j) v) ((C+1)*n^L) :=
          fun j => (hC n hn v hv j).trans (Nat.mul_le_mul_right _ (by omega))
    · simp only [evalCobham, lenDeg, Nat.mul_assoc]
      exact (hA _ hN _ hw).trans (Nat.mul_le_mul_left A (lift_pow le_rfl))
    · rw [cobhamTime, timeDeg, Nat.add_mul]
      have h := (hU _ hN _ hw).trans (Nat.mul_le_mul_left U (lift_pow le_rfl))
      rw [← Nat.mul_assoc] at h
      have hsum := sum_le _ _ (hT n hn v hv)
      rw [← Nat.mul_assoc] at hsum
      exact Nat.add_le_add (hsum.trans (raise_pow hn (le_max_left ..) _))
        (h.trans (raise_pow hn (le_max_right ..) _))
  | brn a s t b ia is it ib =>
    simpa only [lenDeg, timeDeg, evalCobham, cobhamTime] using
      (brn_poly ia.1 ib.1 ia.2 ib.2 is.2 it.2)

lemma unary_max (x : Nat) : maxBitLen (fun _ : Fin 1 => x) = bitLen x := by
  simp [maxBitLen, maxNatTuple]

def tower : Nat → Cobham 1
  | 0 => .proj 0
  | d+1 => .smash (.proj 0) (tower d)

lemma tower_degree (d : Nat) : lenDeg (tower d) = d+1 := by
  induction d <;> simp [tower, lenDeg, *] <;> omega

lemma tower_len (d x : Nat) : bitLen x ^ (d+1) ≤ bitLen (evalCobham (tower d) (fun _ => x)) := by
  induction d with
  | zero => simp [tower, evalCobham]
  | succ d ih =>
    rw [tower, evalCobham, smashHF, power_len, pow_succ, evalCobham, Nat.mul_comm]
    exact (Nat.mul_le_mul_left _ ih).trans (Nat.le_succ _)

lemma exp_bound (C d : Nat) : ∃ n : Nat, C*(n+2)^d ≤ 2^n := by
  have h := (Asymptotics.isLittleO_iff_nat_mul_le.mp
    (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) d (r := 2) (by norm_num))) (4*C)
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1 h
  have hs := hm (m+2) (by omega)
  simp only [Real.norm_eq_abs, abs_pow, Nat.abs_cast, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)] at hs
  have hn : (4*C)*((m+2)^d) ≤ 2^(m+2) := by exact_mod_cast hs
  rw [pow_add, Nat.mul_assoc] at hn
  exact ⟨m, by omega⟩

end OMA.P_mo_265546

open OMA.P_mo_265546

theorem OMA.solution : type_of% @OMA.S_mo_265546.main := by
  have bounds k (f : Cobham k) : ∃ C : Nat, ∀ v : Fin k → Nat,
      bitLen (evalCobham f v) ≤ C*(maxBitLen v+1)^lenDeg f ∧
      cobhamTime f v ≤ C*(maxBitLen v+1)^timeDeg f := by
    obtain ⟨⟨A,hA⟩,⟨B,hB⟩⟩ := all_poly f
    refine ⟨A+B, fun v => ?_⟩
    have h : Small v (maxBitLen v + 1) := fun i =>
      ((max_iff (fun j => bitLen (v j)) _).1 (le_refl _) i).trans (Nat.le_succ _)
    exact ⟨(hA _ (by omega) v h).trans (Nat.mul_le_mul_right _ (by omega)),
      (hB _ (by omega) v h).trans (Nat.mul_le_mul_right _ (by omega))⟩
  refine ⟨⟨fun n => by simpa [size_eq] using Nat.lt_size_self n,
    fun _ _ => len_mono, odd_len, fun x y => power_len _⟩, bounds, ?_, ?_⟩
  · intro d
    refine ⟨tower d, tower_degree _, fun f hf => ?_⟩
    obtain ⟨C,hC⟩ := bounds 1 f
    let n := C*2^d+1
    let x := 2^n
    have hx : bitLen x = n+1 := power_len _
    have hb := (hC (fun _ => x)).1
    rw [unary_max, hx] at hb
    have h := (hb.trans (raise_pow (by omega) hf _)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show n+1+1 ≤ 2*(n+1) by omega) d))
    rw [mul_pow, ← Nat.mul_assoc] at h
    have hp := Nat.pow_pos (show 0 < n+1 by omega) (n := d)
    refine ⟨x, lt_of_le_of_lt h (lt_of_lt_of_le ?_ (tower_len d x))⟩
    rw [hx, pow_succ]
    exact Nat.mul_lt_mul_of_pos_right (show C*2^d < n+1 by dsimp [n]; omega) hp |>.trans_le (by rw [Nat.mul_comm])
  · rintro ⟨f,hf⟩
    obtain ⟨C,hC⟩ := bounds 1 f
    obtain ⟨n, hn⟩ := exp_bound C (lenDeg f)
    have h := (hC (fun _ => 2^n)).1
    rw [hf, unary_max, power_len, power_len] at h
    change 2^n+1 ≤ C*(n+2)^lenDeg f at h
    omega
