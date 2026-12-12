import OMAReductions.R_oeis_a308662_R2

/-! A kernel certificate for 200 million integers. The two quadratic summands
are encoded as powers of 2^40 in each residue class modulo 16. Multiplying
these packed integers adds exponents. A nonzero digit therefore gives the
required witnesses, since each packed sum has fewer than 2^40 summands.
The two exceptions to the small smooth-square list are checked directly.
Credit: @zxcipo753. The finite subproblem is from @perturbedmuffin. -/
namespace SumCertificate308662

private def digitBase : ℕ := 2^40
private def code (l : List ℕ) : ℕ := (l.map (digitBase ^ ·)).sum
private def Rep (v bound : ℕ) (P : ℕ → Prop) : Prop :=
  ∃ l : List ℕ, l.length ≤ bound ∧ code l = v ∧ ∀ e ∈ l, P e

private theorem rep_zero (s : ℕ) (P : ℕ → Prop) : Rep 0 s P :=
  ⟨[], by simp, by simp [code], by simp⟩
private theorem rep_one {P : ℕ → Prop} (h : P 0) : Rep 1 1 P :=
  ⟨[0], by decide, by simp [code], by simpa using h⟩
private theorem Rep.mono {v b B : ℕ} {P Q : ℕ → Prop} (h : Rep v b P) (hb : b ≤ B)
    (hp : ∀ e, P e → Q e) : Rep v B Q := by
  obtain ⟨l, hl, hv, H⟩ := h
  exact ⟨l, hl.trans hb, hv, fun e he => hp e (H e he)⟩
private theorem Rep.add {v w b c : ℕ} {P : ℕ → Prop}
    (h : Rep v b P) (k : Rep w c P) : Rep (v+w) (b+c) P := by
  obtain ⟨l, hl, hv, H⟩ := h
  obtain ⟨m, hm, hw, K⟩ := k
  refine ⟨l++m, by simp; omega, by simp [code] at hv hw ⊢; omega, ?_⟩
  intro e he
  exact (List.mem_append.mp he).elim (H e) (K e)

private lemma code_shift (l : List ℕ) (d : ℕ) :
    code (l.map (·+d)) = code l <<< (40*d) := by
  rw [Nat.shiftLeft_eq, show 2^(40*d) = digitBase^d by rw [pow_mul]; rfl]
  induction l with
  | nil => simp [code]
  | cons n l ih =>
    simpa [code, pow_add, add_mul] using congrArg (digitBase^n*digitBase^d + ·) ih

private theorem Rep.shift {v b : ℕ} {P Q : ℕ → Prop} (h : Rep v b P) (d : ℕ)
    (hh : ∀ i, P i → Q (i+d)) : Rep (v <<< (40*d)) b Q := by
  obtain ⟨l, hl, hv, H⟩ := h
  refine ⟨l.map (·+d), by simpa using hl, by rw [code_shift, hv], ?_⟩
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
  exact hh i (H i hi)

private def sums (l m : List ℕ) : List ℕ := l.flatMap fun e => m.map (·+e)
private lemma length_sums (l m : List ℕ) : (sums l m).length = l.length*m.length := by
  induction l with
  | nil => simp [sums]
  | cons n l ih => simpa [sums, Nat.succ_mul, Nat.add_comm] using congrArg (m.length + ·) ih
private lemma code_sums (l m : List ℕ) : code (sums l m) = code l*code m := by
  induction l with
  | nil => simp [sums, code]
  | cons n l ih =>
    change code ((m.map (·+n)) ++ sums l m) = _
    rw [show ∀ x y, code (x++y) = code x + code y by simp [code],
      code_shift, Nat.shiftLeft_eq, ih]
    simp only [code, List.map_cons, List.sum_cons, add_mul]
    rw [pow_mul]
    simp [digitBase, Nat.mul_comm]
private theorem Rep.mul {v w b c : ℕ} {P Q U : ℕ → Prop}
    (h : Rep v b P) (k : Rep w c Q) (hab : ∀ i j, P i → Q j → U (i+j)) :
    Rep (v*w) (b*c) U := by
  obtain ⟨l, hl, hv, H⟩ := h
  obtain ⟨m, hm, hw, K⟩ := k
  refine ⟨sums l m, by rw [length_sums]; exact Nat.mul_le_mul hl hm,
    by rw [code_sums, hv, hw], ?_⟩
  intro e he
  obtain ⟨i, hi, hs⟩ := List.mem_flatMap.mp he
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
  simpa [Nat.add_comm] using hab i j (H i hi) (K j hj)

private def packed (f : ℕ → ℕ) (r : ℕ) : ℕ → ℕ → ℕ
  | 0, i => if f i % 16 = r then 1 else 0
  | h+1, i =>
    let j := i + (1 <<< h)
    packed f r h i + ((packed f r h j) <<< (40 * (f j / 16 - f i / 16)))

private theorem packed_spec (f : ℕ → ℕ) (hf : Monotone f) (r h i : ℕ) :
    Rep (packed f r h i) (2^h) (fun e => ∃ x, f x = 16*(f i/16+e)+r) := by
  induction h generalizing i with
  | zero =>
    simp only [packed, pow_zero]
    split
    · rename_i he; exact rep_one ⟨i,by omega⟩
    · exact rep_zero _ _
  | succ h ih =>
    rw [packed, pow_succ, Nat.mul_two]
    apply Rep.add (ih i)
    apply Rep.shift (ih _) _ 
    rintro e ⟨x,hx⟩
    have hh := hf (Nat.le_add_right i (1 <<< h))
    exact ⟨x,by omega⟩

private def Fterm (n : ℕ) : Prop := ∃ c : ℤ, (n:ℤ) = c*(3*c+1)
private def Gterm (n : ℕ) : Prop := ∃ d : ℤ, (n:ℤ) = d*(3*d+2)
private def Hterm (n : ℕ) : Prop := ∃ a b : ℕ, ∃ d : ℤ,
  (n:ℤ) = (((2^a*5^b)^2 : ℕ):ℤ) + d*(3*d+2)
private def Result (n : ℕ) : Prop := ∃ a b : ℕ, ∃ c d : ℤ,
  (n:ℤ) = (((2^a*5^b)^2 : ℕ):ℤ) + c*(3*c+1) + d*(3*d+2)

private def signedPack (q r : ℕ) : ℕ :=
  packed (fun i => i*(3*i+q)) r 13 0 + packed (fun i => i*(3*i-q)) r 13 0

private lemma signed_spec (q r : ℕ) (hq : q ≤ 2) :
    Rep (signedPack q r) 16384
      (fun e => ∃ z : ℤ, ((16*e+r : ℕ):ℤ) = z*(3*z+q)) := by
  have hplus : Monotone (fun i : ℕ => i*(3*i+q)) := fun a b h =>
    Nat.mul_le_mul h (by omega)
  have hminus : Monotone (fun i : ℕ => i*(3*i-q)) := fun a b h =>
    Nat.mul_le_mul h (by omega)
  apply Rep.add (b := 8192) (c := 8192)
  · apply (packed_spec _ hplus r 13 0).mono (by decide)
    rintro e ⟨x, hx⟩
    refine ⟨(x:ℤ), ?_⟩
    simp at hx
    exact_mod_cast hx.symm
  · apply (packed_spec _ hminus r 13 0).mono (by decide)
    rintro e ⟨x, hx⟩
    simp at hx
    refine ⟨-(x:ℤ), ?_⟩
    cases x with
    | zero =>
      have he : e=0 := by omega
      have hr : r=0 := by omega
      subst e; subst r; simp
    | succ x =>
      have hle : q ≤ 3*(x+1) := by omega
      have h := congrArg (fun n : ℕ => (n:ℤ)) hx.symm
      push_cast [Nat.cast_sub hle] at h ⊢
      linarith only [h]

private lemma shift_smooth (j k a b d : ℕ) (eqn : 16*d+j=k+(2^a*5^b)^2) :
    Rep (signedPack 2 k <<< (40*d)) 16384 (fun e => Hterm (16*e+j)) := by
  apply (signed_spec 2 k (by decide)).shift d
  rintro e ⟨z,hz⟩
  refine ⟨a,b,z,?_⟩
  have he : 16*(e+d)+j = (16*e+k)+(2^a*5^b)^2 := by omega
  rw [he]
  push_cast at hz ⊢
  linarith only [hz]
private lemma combine (i j r d : ℕ) (eqn : i+j=16*d+r) {u B : ℕ}
    (hu : Rep u B (fun e => Hterm (16*e+j))) :
    Rep ((signedPack 1 i * u) <<< (40*d)) (16384*B) (fun e => Result (16*e+r)) := by
  have hp := (signed_spec 1 i (by decide)).mul hu (U := fun e => Result (16*e+i+j)) (by
    rintro x y ⟨c,hc⟩ ⟨a,b,z,hz⟩
    exact ⟨a,b,c,z, by push_cast at hc hz ⊢; linarith only [hc,hz]⟩)
  apply hp.shift d
  intro e he
  convert he using 1 <;> omega

private def spread : ℕ → ℕ → ℕ
  | 0, v => v
  | h+1, v => let y := spread h v; y ||| (y >>> (1 <<< h))
private lemma spread_bit {v h i : ℕ} (hv : (spread h v).testBit i = true) :
    ∃ j < 2^h, v.testBit (i+j) = true := by
  induction h generalizing i with
  | zero => exact ⟨0, by decide, by simpa [spread] using hv⟩
  | succ h ih =>
    simp only [spread, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight,
      Nat.one_shiftLeft] at hv
    rcases hv with H | H
    · obtain ⟨j,hj,he⟩ := ih H
      exact ⟨j,by rw [pow_succ]; omega,he⟩
    · obtain ⟨j,hj,he⟩ := ih H
      exact ⟨2^h+j,by rw [pow_succ]; omega,by simpa only [Nat.add_left_comm, Nat.add_assoc, Nat.add_comm] using he⟩

private lemma code_omit (l : List ℕ) (j : ℕ) (hj : j ∉ l) :
    ∃ u v, code l = digitBase^(j+1)*u+v ∧ v ≤ l.length*digitBase^(j-1) ∧ (j=0 → v=0) := by
  induction l with
  | nil => exact ⟨0,0,by simp [code],by simp,fun _ => rfl⟩
  | cons x l ih =>
    simp only [List.mem_cons, not_or] at hj
    obtain ⟨u,v,he,hb,hz⟩ := ih hj.2
    have add : code (x::l) = digitBase^x+code l := by simp [code]
    by_cases hh : x < j
    · have small : digitBase^x ≤ digitBase^(j-1) := Nat.pow_le_pow_right
        (by decide : 0 < digitBase) (by omega)
      exact ⟨u,digitBase^x+v,by rw [add,he]; omega,
        by simp only [List.length_cons,Nat.succ_mul]; omega,by omega⟩
    · have hx : digitBase^x=digitBase^(j+1)*digitBase^(x-(j+1)) := by
        rw [← pow_add]; congr 1; omega
      exact ⟨digitBase^(x-(j+1))+u,v,by rw [add,he,hx]; ring,
        by simp only [List.length_cons,Nat.succ_mul]; omega,hz⟩

private lemma digit_sound {A b j s : ℕ} {P : ℕ → Prop} (h : Rep A b P) (hb : b < digitBase)
    (hs : s < 40) (H : A.testBit (40*j+s) = true) : P j := by
  obtain ⟨l,hl,ha,Hl⟩ := h
  by_contra bad
  obtain ⟨u,v,he,hv,hz⟩ := code_omit l j (fun hm => bad (Hl j hm))
  have hvj : v < digitBase^j := by
    cases j with
    | zero => simp [hz rfl]
    | succ j =>
      simp only [Nat.succ_sub_one] at hv
      rw [pow_succ, Nat.mul_comm]
      exact hv.trans_lt (Nat.mul_lt_mul_of_pos_right (hl.trans_lt hb) (Nat.pow_pos (by decide : 0 < digitBase)))
  have hpow (t : ℕ) : digitBase^t = 2^(40*t) := by rw [pow_mul]; rfl
  rw [← ha,he,hpow,Nat.testBit_two_pow_mul_add u
      ((by rw [← hpow]; exact hvj.trans_le (Nat.pow_le_pow_right (by decide) (by omega))))] at H
  simp only [if_pos (show 40*j+s < 40*(j+1) by omega)] at H
  have hh := Nat.testBit_lt_two_pow (i:=40*j+s) (x:=v)
    ((hpow j ▸ hvj).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  simp_all

private def flags : ℕ → ℕ
  | 0 => 1
  | h+1 => let x := flags h; x ||| (x <<< (40*(1 <<< h)))

private lemma flags_bit (d j : ℕ) (h : j < 2^d) : (flags d).testBit (40*j) = true := by
  induction d generalizing j with
  | zero =>
    have hj : j=0 := by simpa using h
    subst j
    decide
  | succ d ih =>
    simp only [flags,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Nat.one_shiftLeft]
    by_cases hh : j < 2^d
    · exact Or.inl (ih j hh)
    · right
      rw [Bool.and_eq_true]
      refine ⟨by simp; omega,?_⟩
      rw [show 40*j - 40*2^d = 40*(j-2^d) by omega]
      apply ih
      rw [pow_succ] at h
      omega

private def mask (n : ℕ) := flags 24 &&& ((1 <<< (40*n))-1)
private lemma mask_bit {n i : ℕ} (hi : i<n) (hn : n ≤ 2^24) :
    (mask n).testBit (40*i) = true := by
  simp only [mask,Nat.testBit_and,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨flags_bit 24 i (hi.trans_le hn),by omega⟩

private def Attains (n : ℕ) := n=0 ∨ Result n
private lemma extra {P : ℕ → Prop} {k : ℕ} (h : P k) : Rep (1 <<< (40*k)) 1 P := by
  apply (rep_one (P := fun e => e=0) rfl).shift k
  rintro x rfl; simpa using h

private lemma read_block {v b r m : ℕ}
    (semantic : Rep v b (fun e => Attains (16*e+r))) (limit : b < digitBase)
    (bound : m ≤ 2^24)
    (cert : ((spread 5 v ||| ((spread 3 v) >>> 32)) &&& mask m) = mask m)
    (e : ℕ) (he : e < m) : Attains (16*e+r) := by
  have btest := congrArg (fun z : ℕ => z.testBit (40*e)) cert
  simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,
    mask_bit he bound,Bool.and_true,Bool.or_eq_true] at btest
  rcases btest with h | h
  · obtain ⟨i,hi,H⟩ := spread_bit h
    exact digit_sound semantic limit (j:=e) (s:=i) (by norm_num at hi; omega) H
  · obtain ⟨i,hi,H⟩ := spread_bit h
    apply digit_sound semantic limit (j:=e) (s:=32+i) (by norm_num at hi; omega)
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using H

private lemma special₁ : Result 92308797 := ⟨8,2,-1044,4003,by norm_num⟩
private lemma special₂ : Result 178171231 := ⟨5,3,2318,6977,by norm_num⟩

private structure Packed (P : ℕ → Prop) where
  value : ℕ
  count : ℕ
  valid : Rep value count P

private def plus {P : ℕ → Prop} (x y : Packed P) : Packed P :=
  ⟨x.value+y.value, x.count+y.count, x.valid.add y.valid⟩
private def gshift (j k a b d : ℕ) (h : 16*d+j=k+(2^a*5^b)^2) :
    Packed (fun e => Hterm (16*e+j)) :=
  ⟨signedPack 2 k <<< (40*d), 16384, shift_smooth j k a b d h⟩
private def merge (i j r d : ℕ) (h : i+j=16*d+r)
    (y : Packed fun e => Hterm (16*e+j)) : Packed (fun e => Attains (16*e+r)) :=
  ⟨(signedPack 1 i * y.value) <<< (40*d),16384*y.count,
    (combine i j r d h y.valid).mono (le_refl _) (fun _ he => Or.inr he)⟩
private def singleton (r k : ℕ) (hk : Attains (16*k+r)) : Packed (fun e => Attains (16*e+r)) :=
  ⟨1 <<< (40*k),1,extra hk⟩

private def row0 : Packed (fun e => Hterm (16*e+0)) :=
  (plus (plus (plus (plus (gshift 0 0 2 0 1 (by decide)) (plus (gshift 0 0 3 0 4 (by decide)) (gshift 0 0 4 0 16 (by decide)))) (plus (gshift 0 0 2 1 25 (by decide)) (plus (gshift 0 0 5 0 64 (by decide)) (gshift 0 0 3 1 100 (by decide))))) (plus (plus (gshift 0 0 6 0 256 (by decide)) (plus (gshift 0 0 4 1 400 (by decide)) (gshift 0 0 2 2 625 (by decide)))) (plus (plus (gshift 0 0 7 0 1024 (by decide)) (gshift 0 0 5 1 1600 (by decide))) (plus (gshift 0 0 3 2 2500 (by decide)) (gshift 0 0 8 0 4096 (by decide)))))) (plus (plus (plus (gshift 0 0 6 1 6400 (by decide)) (plus (gshift 0 0 4 2 10000 (by decide)) (gshift 0 0 2 3 15625 (by decide)))) (plus (plus (gshift 0 0 9 0 16384 (by decide)) (gshift 0 0 7 1 25600 (by decide))) (plus (gshift 0 0 5 2 40000 (by decide)) (gshift 0 0 3 3 62500 (by decide))))) (plus (plus (gshift 0 0 10 0 65536 (by decide)) (plus (gshift 0 0 8 1 102400 (by decide)) (gshift 0 0 6 2 160000 (by decide)))) (plus (plus (gshift 0 0 4 3 250000 (by decide)) (gshift 0 0 11 0 262144 (by decide))) (plus (gshift 0 0 2 4 390625 (by decide)) (gshift 0 0 9 1 409600 (by decide)))))))

private def row1 : Packed (fun e => Hterm (16*e+1)) :=
  (plus (plus (plus (plus (plus (gshift 1 0 0 0 0 (by decide)) (gshift 1 1 2 0 1 (by decide))) (plus (gshift 1 8 0 1 2 (by decide)) (gshift 1 1 3 0 4 (by decide)))) (plus (plus (gshift 1 1 4 0 16 (by decide)) (gshift 1 1 2 1 25 (by decide))) (plus (gshift 1 0 0 2 39 (by decide)) (gshift 1 1 5 0 64 (by decide))))) (plus (plus (plus (gshift 1 1 3 1 100 (by decide)) (gshift 1 1 6 0 256 (by decide))) (plus (gshift 1 1 4 1 400 (by decide)) (gshift 1 1 2 2 625 (by decide)))) (plus (plus (gshift 1 8 0 3 977 (by decide)) (gshift 1 1 7 0 1024 (by decide))) (plus (gshift 1 1 5 1 1600 (by decide)) (gshift 1 1 3 2 2500 (by decide)))))) (plus (plus (plus (plus (gshift 1 1 8 0 4096 (by decide)) (gshift 1 1 6 1 6400 (by decide))) (plus (gshift 1 1 4 2 10000 (by decide)) (gshift 1 1 2 3 15625 (by decide)))) (plus (plus (gshift 1 1 9 0 16384 (by decide)) (gshift 1 0 0 4 24414 (by decide))) (plus (gshift 1 1 7 1 25600 (by decide)) (gshift 1 1 5 2 40000 (by decide))))) (plus (plus (plus (gshift 1 1 3 3 62500 (by decide)) (gshift 1 1 10 0 65536 (by decide))) (plus (gshift 1 1 8 1 102400 (by decide)) (gshift 1 1 6 2 160000 (by decide)))) (plus (plus (gshift 1 1 4 3 250000 (by decide)) (gshift 1 1 11 0 262144 (by decide))) (plus (gshift 1 1 2 4 390625 (by decide)) (plus (gshift 1 1 9 1 409600 (by decide)) (gshift 1 8 0 5 610352 (by decide))))))))

private def row2 : Packed (fun e => Hterm (16*e+2)) :=
  (plus (gshift 2 1 0 0 0 (by decide)) (plus (gshift 2 1 0 2 39 (by decide)) (gshift 2 1 0 4 24414 (by decide))))

private def row4 : Packed (fun e => Hterm (16*e+4)) :=
  (plus (plus (gshift 4 0 1 0 0 (by decide)) (gshift 4 0 1 1 6 (by decide))) (plus (gshift 4 0 1 2 156 (by decide)) (plus (gshift 4 0 1 3 3906 (by decide)) (gshift 4 0 1 4 97656 (by decide)))))

private def row5 : Packed (fun e => Hterm (16*e+5)) :=
  (plus (plus (plus (plus (plus (gshift 5 1 1 0 0 (by decide)) (gshift 5 5 2 0 1 (by decide))) (plus (gshift 5 5 3 0 4 (by decide)) (gshift 5 1 1 1 6 (by decide)))) (plus (plus (gshift 5 5 4 0 16 (by decide)) (gshift 5 5 2 1 25 (by decide))) (plus (gshift 5 5 5 0 64 (by decide)) (gshift 5 5 3 1 100 (by decide))))) (plus (plus (plus (gshift 5 1 1 2 156 (by decide)) (gshift 5 5 6 0 256 (by decide))) (plus (gshift 5 5 4 1 400 (by decide)) (gshift 5 5 2 2 625 (by decide)))) (plus (plus (gshift 5 5 7 0 1024 (by decide)) (gshift 5 5 5 1 1600 (by decide))) (plus (gshift 5 5 3 2 2500 (by decide)) (gshift 5 1 1 3 3906 (by decide)))))) (plus (plus (plus (plus (gshift 5 5 8 0 4096 (by decide)) (gshift 5 5 6 1 6400 (by decide))) (plus (gshift 5 5 4 2 10000 (by decide)) (gshift 5 5 2 3 15625 (by decide)))) (plus (plus (gshift 5 5 9 0 16384 (by decide)) (gshift 5 5 7 1 25600 (by decide))) (plus (gshift 5 5 5 2 40000 (by decide)) (gshift 5 5 3 3 62500 (by decide))))) (plus (plus (plus (gshift 5 5 10 0 65536 (by decide)) (gshift 5 1 1 4 97656 (by decide))) (plus (gshift 5 5 8 1 102400 (by decide)) (gshift 5 5 6 2 160000 (by decide)))) (plus (plus (gshift 5 5 4 3 250000 (by decide)) (gshift 5 5 11 0 262144 (by decide))) (plus (gshift 5 5 2 4 390625 (by decide)) (gshift 5 5 9 1 409600 (by decide)))))))

private def row6 : Packed (fun e => Hterm (16*e+6)) :=
  (plus (gshift 6 5 0 0 0 (by decide)) (plus (gshift 6 5 0 2 39 (by decide)) (gshift 6 5 0 4 24414 (by decide))))

private def row8 : Packed (fun e => Hterm (16*e+8)) :=
  (plus (plus (plus (plus (gshift 8 8 2 0 1 (by decide)) (plus (gshift 8 8 3 0 4 (by decide)) (gshift 8 8 4 0 16 (by decide)))) (plus (gshift 8 8 2 1 25 (by decide)) (plus (gshift 8 8 5 0 64 (by decide)) (gshift 8 8 3 1 100 (by decide))))) (plus (plus (gshift 8 8 6 0 256 (by decide)) (plus (gshift 8 8 4 1 400 (by decide)) (gshift 8 8 2 2 625 (by decide)))) (plus (plus (gshift 8 8 7 0 1024 (by decide)) (gshift 8 8 5 1 1600 (by decide))) (plus (gshift 8 8 3 2 2500 (by decide)) (gshift 8 8 8 0 4096 (by decide)))))) (plus (plus (plus (gshift 8 8 6 1 6400 (by decide)) (plus (gshift 8 8 4 2 10000 (by decide)) (gshift 8 8 2 3 15625 (by decide)))) (plus (plus (gshift 8 8 9 0 16384 (by decide)) (gshift 8 8 7 1 25600 (by decide))) (plus (gshift 8 8 5 2 40000 (by decide)) (gshift 8 8 3 3 62500 (by decide))))) (plus (plus (gshift 8 8 10 0 65536 (by decide)) (plus (gshift 8 8 8 1 102400 (by decide)) (gshift 8 8 6 2 160000 (by decide)))) (plus (plus (gshift 8 8 4 3 250000 (by decide)) (gshift 8 8 11 0 262144 (by decide))) (plus (gshift 8 8 2 4 390625 (by decide)) (gshift 8 8 9 1 409600 (by decide)))))))

private def row9 : Packed (fun e => Hterm (16*e+9)) :=
  (plus (plus (plus (gshift 9 8 0 0 0 (by decide)) (gshift 9 5 1 0 0 (by decide))) (plus (gshift 9 0 0 1 1 (by decide)) (plus (gshift 9 5 1 1 6 (by decide)) (gshift 9 8 0 2 39 (by decide))))) (plus (plus (gshift 9 5 1 2 156 (by decide)) (plus (gshift 9 0 0 3 976 (by decide)) (gshift 9 5 1 3 3906 (by decide)))) (plus (gshift 9 8 0 4 24414 (by decide)) (plus (gshift 9 5 1 4 97656 (by decide)) (gshift 9 0 0 5 610351 (by decide))))))

private def row10 : Packed (fun e => Hterm (16*e+10)) :=
  (plus (gshift 10 1 0 1 1 (by decide)) (plus (gshift 10 1 0 3 976 (by decide)) (gshift 10 1 0 5 610351 (by decide))))

private def row12 : Packed (fun e => Hterm (16*e+12)) :=
  (plus (plus (gshift 12 8 1 0 0 (by decide)) (gshift 12 8 1 1 6 (by decide))) (plus (gshift 12 8 1 2 156 (by decide)) (plus (gshift 12 8 1 3 3906 (by decide)) (gshift 12 8 1 4 97656 (by decide)))))

private def row14 : Packed (fun e => Hterm (16*e+14)) :=
  (plus (gshift 14 5 0 1 1 (by decide)) (plus (gshift 14 5 0 3 976 (by decide)) (gshift 14 5 0 5 610351 (by decide))))

private def data0 : Packed (fun e => Attains (16*e+0)) :=
  (plus (plus (plus (merge 0 0 0 0 (by decide) row0) (merge 2 14 0 1 (by decide) row14)) (plus (merge 4 12 0 1 (by decide) row12) (merge 6 10 0 1 (by decide) row10))) (plus (plus (merge 8 8 0 1 (by decide) row8) (merge 10 6 0 1 (by decide) row6)) (plus (merge 12 4 0 1 (by decide) row4) (plus (merge 14 2 0 1 (by decide) row2) (singleton 0 0 (Or.inl rfl))))))
private theorem bound0 : data0.count < digitBase := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private theorem checked0 :
    ((spread 5 data0.value ||| ((spread 3 data0.value) >>> 32)) &&& mask 12500001) = mask 12500001 := by
  decide +kernel
private theorem case0 (e : ℕ) (h : 16*e+0 ≤ 200000000) : Attains (16*e+0) :=
  read_block data0.valid bound0 (by decide) checked0 e (by omega)

private def data1 : Packed (fun e => Attains (16*e+1)) :=
  (plus (merge 0 1 1 0 (by decide) row1) (plus (merge 8 9 1 1 (by decide) row9) (merge 12 5 1 1 (by decide) row5)))
private theorem bound1 : data1.count < digitBase := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private theorem checked1 :
    ((spread 5 data1.value ||| ((spread 3 data1.value) >>> 32)) &&& mask 12500000) = mask 12500000 := by
  decide +kernel
private theorem case1 (e : ℕ) (h : 16*e+1 ≤ 200000000) : Attains (16*e+1) :=
  read_block data1.valid bound1 (by decide) checked1 e (by omega)

private def data2 : Packed (fun e => Attains (16*e+2)) :=
  (plus (plus (plus (merge 0 2 2 0 (by decide) row2) (merge 2 0 2 0 (by decide) row0)) (plus (merge 4 14 2 1 (by decide) row14) (merge 6 12 2 1 (by decide) row12))) (plus (plus (merge 8 10 2 1 (by decide) row10) (merge 10 8 2 1 (by decide) row8)) (plus (merge 12 6 2 1 (by decide) row6) (merge 14 4 2 1 (by decide) row4))))
private theorem bound2 : data2.count < digitBase := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private theorem checked2 :
    ((spread 5 data2.value ||| ((spread 3 data2.value) >>> 32)) &&& mask 12500000) = mask 12500000 := by
  decide +kernel
private theorem case2 (e : ℕ) (h : 16*e+2 ≤ 200000000) : Attains (16*e+2) :=
  read_block data2.valid bound2 (by decide) checked2 e (by omega)

private def data3 : Packed (fun e => Attains (16*e+3)) :=
  (plus (merge 2 1 3 0 (by decide) row1) (plus (merge 10 9 3 1 (by decide) row9) (merge 14 5 3 1 (by decide) row5)))
private theorem bound3 : data3.count < digitBase := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private theorem checked3 :
    ((spread 5 data3.value ||| ((spread 3 data3.value) >>> 32)) &&& mask 12500000) = mask 12500000 := by
  decide +kernel
private theorem case3 (e : ℕ) (h : 16*e+3 ≤ 200000000) : Attains (16*e+3) :=
  read_block data3.valid bound3 (by decide) checked3 e (by omega)

private def data4 : Packed (fun e => Attains (16*e+4)) :=
  (plus (plus (plus (merge 0 4 4 0 (by decide) row4) (merge 2 2 4 0 (by decide) row2)) (plus (merge 4 0 4 0 (by decide) row0) (merge 6 14 4 1 (by decide) row14))) (plus (plus (merge 8 12 4 1 (by decide) row12) (merge 10 10 4 1 (by decide) row10)) (plus (merge 12 8 4 1 (by decide) row8) (merge 14 6 4 1 (by decide) row6))))
private theorem bound4 : data4.count < digitBase := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private theorem checked4 :
    ((spread 5 data4.value ||| ((spread 3 data4.value) >>> 32)) &&& mask 12500000) = mask 12500000 := by
  decide +kernel
private theorem case4 (e : ℕ) (h : 16*e+4 ≤ 200000000) : Attains (16*e+4) :=
  read_block data4.valid bound4 (by decide) checked4 e (by omega)

private def data5 : Packed (fun e => Attains (16*e+5)) :=
  (plus (merge 0 5 5 0 (by decide) row5) (plus (merge 4 1 5 0 (by decide) row1) (merge 12 9 5 1 (by decide) row9)))
private theorem bound5 : data5.count < digitBase := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private theorem checked5 :
    ((spread 5 data5.value ||| ((spread 3 data5.value) >>> 32)) &&& mask 12500000) = mask 12500000 := by
  decide +kernel
private theorem case5 (e : ℕ) (h : 16*e+5 ≤ 200000000) : Attains (16*e+5) :=
  read_block data5.valid bound5 (by decide) checked5 e (by omega)

private def data6 : Packed (fun e => Attains (16*e+6)) :=
  (plus (plus (plus (merge 0 6 6 0 (by decide) row6) (merge 2 4 6 0 (by decide) row4)) (plus (merge 4 2 6 0 (by decide) row2) (merge 6 0 6 0 (by decide) row0))) (plus (plus (merge 8 14 6 1 (by decide) row14) (merge 10 12 6 1 (by decide) row12)) (plus (merge 12 10 6 1 (by decide) row10) (merge 14 8 6 1 (by decide) row8))))
private theorem bound6 : data6.count < digitBase := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private theorem checked6 :
    ((spread 5 data6.value ||| ((spread 3 data6.value) >>> 32)) &&& mask 12500000) = mask 12500000 := by
  decide +kernel
private theorem case6 (e : ℕ) (h : 16*e+6 ≤ 200000000) : Attains (16*e+6) :=
  read_block data6.valid bound6 (by decide) checked6 e (by omega)

private def data7 : Packed (fun e => Attains (16*e+7)) :=
  (plus (merge 2 5 7 0 (by decide) row5) (plus (merge 6 1 7 0 (by decide) row1) (merge 14 9 7 1 (by decide) row9)))
private theorem bound7 : data7.count < digitBase := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private theorem checked7 :
    ((spread 5 data7.value ||| ((spread 3 data7.value) >>> 32)) &&& mask 12500000) = mask 12500000 := by
  decide +kernel
private theorem case7 (e : ℕ) (h : 16*e+7 ≤ 200000000) : Attains (16*e+7) :=
  read_block data7.valid bound7 (by decide) checked7 e (by omega)

private def data8 : Packed (fun e => Attains (16*e+8)) :=
  (plus (plus (plus (merge 0 8 8 0 (by decide) row8) (merge 2 6 8 0 (by decide) row6)) (plus (merge 4 4 8 0 (by decide) row4) (merge 6 2 8 0 (by decide) row2))) (plus (plus (merge 8 0 8 0 (by decide) row0) (merge 10 14 8 1 (by decide) row14)) (plus (merge 12 12 8 1 (by decide) row12) (merge 14 10 8 1 (by decide) row10))))
private theorem bound8 : data8.count < digitBase := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private theorem checked8 :
    ((spread 5 data8.value ||| ((spread 3 data8.value) >>> 32)) &&& mask 12500000) = mask 12500000 := by
  decide +kernel
private theorem case8 (e : ℕ) (h : 16*e+8 ≤ 200000000) : Attains (16*e+8) :=
  read_block data8.valid bound8 (by decide) checked8 e (by omega)

private def data9 : Packed (fun e => Attains (16*e+9)) :=
  (plus (merge 0 9 9 0 (by decide) row9) (plus (merge 4 5 9 0 (by decide) row5) (merge 8 1 9 0 (by decide) row1)))
private theorem bound9 : data9.count < digitBase := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private theorem checked9 :
    ((spread 5 data9.value ||| ((spread 3 data9.value) >>> 32)) &&& mask 12500000) = mask 12500000 := by
  decide +kernel
private theorem case9 (e : ℕ) (h : 16*e+9 ≤ 200000000) : Attains (16*e+9) :=
  read_block data9.valid bound9 (by decide) checked9 e (by omega)

private def data10 : Packed (fun e => Attains (16*e+10)) :=
  (plus (plus (plus (merge 0 10 10 0 (by decide) row10) (merge 2 8 10 0 (by decide) row8)) (plus (merge 4 6 10 0 (by decide) row6) (merge 6 4 10 0 (by decide) row4))) (plus (plus (merge 8 2 10 0 (by decide) row2) (merge 10 0 10 0 (by decide) row0)) (plus (merge 12 14 10 1 (by decide) row14) (merge 14 12 10 1 (by decide) row12))))
private theorem bound10 : data10.count < digitBase := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private theorem checked10 :
    ((spread 5 data10.value ||| ((spread 3 data10.value) >>> 32)) &&& mask 12500000) = mask 12500000 := by
  decide +kernel
private theorem case10 (e : ℕ) (h : 16*e+10 ≤ 200000000) : Attains (16*e+10) :=
  read_block data10.valid bound10 (by decide) checked10 e (by omega)

private def data11 : Packed (fun e => Attains (16*e+11)) :=
  (plus (merge 2 9 11 0 (by decide) row9) (plus (merge 6 5 11 0 (by decide) row5) (merge 10 1 11 0 (by decide) row1)))
private theorem bound11 : data11.count < digitBase := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private theorem checked11 :
    ((spread 5 data11.value ||| ((spread 3 data11.value) >>> 32)) &&& mask 12500000) = mask 12500000 := by
  decide +kernel
private theorem case11 (e : ℕ) (h : 16*e+11 ≤ 200000000) : Attains (16*e+11) :=
  read_block data11.valid bound11 (by decide) checked11 e (by omega)

private def data12 : Packed (fun e => Attains (16*e+12)) :=
  (plus (plus (plus (merge 0 12 12 0 (by decide) row12) (merge 2 10 12 0 (by decide) row10)) (plus (merge 4 8 12 0 (by decide) row8) (merge 6 6 12 0 (by decide) row6))) (plus (plus (merge 8 4 12 0 (by decide) row4) (merge 10 2 12 0 (by decide) row2)) (plus (merge 12 0 12 0 (by decide) row0) (merge 14 14 12 1 (by decide) row14))))
private theorem bound12 : data12.count < digitBase := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private theorem checked12 :
    ((spread 5 data12.value ||| ((spread 3 data12.value) >>> 32)) &&& mask 12500000) = mask 12500000 := by
  decide +kernel
private theorem case12 (e : ℕ) (h : 16*e+12 ≤ 200000000) : Attains (16*e+12) :=
  read_block data12.valid bound12 (by decide) checked12 e (by omega)

private def data13 : Packed (fun e => Attains (16*e+13)) :=
  (plus (plus (merge 4 9 13 0 (by decide) row9) (merge 8 5 13 0 (by decide) row5)) (plus (merge 12 1 13 0 (by decide) row1) (singleton 13 5769299 (Or.inr special₁))))
private theorem bound13 : data13.count < digitBase := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private theorem checked13 :
    ((spread 5 data13.value ||| ((spread 3 data13.value) >>> 32)) &&& mask 12500000) = mask 12500000 := by
  decide +kernel
private theorem case13 (e : ℕ) (h : 16*e+13 ≤ 200000000) : Attains (16*e+13) :=
  read_block data13.valid bound13 (by decide) checked13 e (by omega)

private def data14 : Packed (fun e => Attains (16*e+14)) :=
  (plus (plus (plus (merge 0 14 14 0 (by decide) row14) (merge 2 12 14 0 (by decide) row12)) (plus (merge 4 10 14 0 (by decide) row10) (merge 6 8 14 0 (by decide) row8))) (plus (plus (merge 8 6 14 0 (by decide) row6) (merge 10 4 14 0 (by decide) row4)) (plus (merge 12 2 14 0 (by decide) row2) (merge 14 0 14 0 (by decide) row0))))
private theorem bound14 : data14.count < digitBase := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private theorem checked14 :
    ((spread 5 data14.value ||| ((spread 3 data14.value) >>> 32)) &&& mask 12500000) = mask 12500000 := by
  decide +kernel
private theorem case14 (e : ℕ) (h : 16*e+14 ≤ 200000000) : Attains (16*e+14) :=
  read_block data14.valid bound14 (by decide) checked14 e (by omega)

private def data15 : Packed (fun e => Attains (16*e+15)) :=
  (plus (plus (merge 6 9 15 0 (by decide) row9) (merge 10 5 15 0 (by decide) row5)) (plus (merge 14 1 15 0 (by decide) row1) (singleton 15 11135701 (Or.inr special₂))))
private theorem bound15 : data15.count < digitBase := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private theorem checked15 :
    ((spread 5 data15.value ||| ((spread 3 data15.value) >>> 32)) &&& mask 12500000) = mask 12500000 := by
  decide +kernel
private theorem case15 (e : ℕ) (h : 16*e+15 ≤ 200000000) : Attains (16*e+15) :=
  read_block data15.valid bound15 (by decide) checked15 e (by omega)

private theorem complete (n : ℕ) (hn : 0 < n) (hb : n ≤ 200000000) : Result n := by
  have hh : Attains n := by
    let e := n/16
    have hr := Nat.mod_lt n (by decide : 0 < 16)
    interval_cases r : n%16
    · have eqn : n = 16*e+0 := by dsimp [e]; omega
      rw [eqn]
      exact case0 e (by omega)
    · have eqn : n = 16*e+1 := by dsimp [e]; omega
      rw [eqn]
      exact case1 e (by omega)
    · have eqn : n = 16*e+2 := by dsimp [e]; omega
      rw [eqn]
      exact case2 e (by omega)
    · have eqn : n = 16*e+3 := by dsimp [e]; omega
      rw [eqn]
      exact case3 e (by omega)
    · have eqn : n = 16*e+4 := by dsimp [e]; omega
      rw [eqn]
      exact case4 e (by omega)
    · have eqn : n = 16*e+5 := by dsimp [e]; omega
      rw [eqn]
      exact case5 e (by omega)
    · have eqn : n = 16*e+6 := by dsimp [e]; omega
      rw [eqn]
      exact case6 e (by omega)
    · have eqn : n = 16*e+7 := by dsimp [e]; omega
      rw [eqn]
      exact case7 e (by omega)
    · have eqn : n = 16*e+8 := by dsimp [e]; omega
      rw [eqn]
      exact case8 e (by omega)
    · have eqn : n = 16*e+9 := by dsimp [e]; omega
      rw [eqn]
      exact case9 e (by omega)
    · have eqn : n = 16*e+10 := by dsimp [e]; omega
      rw [eqn]
      exact case10 e (by omega)
    · have eqn : n = 16*e+11 := by dsimp [e]; omega
      rw [eqn]
      exact case11 e (by omega)
    · have eqn : n = 16*e+12 := by dsimp [e]; omega
      rw [eqn]
      exact case12 e (by omega)
    · have eqn : n = 16*e+13 := by dsimp [e]; omega
      rw [eqn]
      exact case13 e (by omega)
    · have eqn : n = 16*e+14 := by dsimp [e]; omega
      rw [eqn]
      exact case14 e (by omega)
    · have eqn : n = 16*e+15 := by dsimp [e]; omega
      rw [eqn]
      exact case15 e (by omega)
  exact hh.resolve_left (by omega)

end SumCertificate308662

theorem OMA.solution : OMA.R_oeis_a308662_R2.H1 := SumCertificate308662.complete
