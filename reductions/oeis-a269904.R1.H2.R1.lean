import OMAReductions.R_oeis_a269904_R1

/-!
# Normal magic squares in all orders at least three

Number the entries from zero. Replace each cell with a two-by-two block of
consecutive numbers. Row sums of the low digits are always three. L, U and X
blocks balance their column and diagonal sums, with one central exchange for
odd half-order. The high digits inherit the smaller square's magic sums.
-/
namespace OMA.R_oeis_a269904_R1_H2_R1
open OMA.S_oeis_a269904

open Finset
private def normal (n : ℕ) : Prop :=
  ∃ B : Fin n → Fin n → ℕ, ∃ s : ℕ, (∀ i j, B i j < n^2) ∧
    Function.Injective (fun c : Fin n × Fin n => B c.1 c.2) ∧ IsMagic n B s

private def digit : Fin 3 → Fin 2 → Fin 2 → ℕ := fun z b c =>
  if z=0 then (if b=0 then (if c=0 then 3 else 0) else (if c=0 then 1 else 2))
  else if z=1 then (if b=0 then (if c=0 then 0 else 3) else (if c=0 then 1 else 2))
  else (if b=0 then (if c=0 then 0 else 3) else (if c=0 then 2 else 1))

private theorem digit_lt : ∀ z b c, digit z b c < 4 := by decide
private theorem digit_inj (z : Fin 3) : Function.Injective (fun p : Fin 2 × Fin 2 => digit z p.1 p.2) := by
  fin_cases z <;> decide
private theorem digit_row : ∀ z b, ∑ c, digit z b c = 3 := by decide

private def idx {m : ℕ} : Fin m × Fin 2 ≃ Fin (m*2) := finProdFinEquiv
private theorem rev_idx {m : ℕ} (x : Fin m × Fin 2) :
    Fin.rev (idx x)=idx (Fin.rev x.1,Fin.rev x.2) := by
  apply Fin.ext
  change m*2-(x.2.val+2*x.1.val+1) = (2-(x.2.val+1))+2*(m-(x.1.val+1))
  have i := x.1.isLt
  have j := x.2.isLt
  omega

private theorem split_sum {m : ℕ} (f : Fin (m*2) → ℕ) :
    ∑ x, f x = ∑ i : Fin m, ∑ b : Fin 2, f (idx (i,b)) := by
  rw [←idx.sum_comp f,Fintype.sum_prod_type]

private theorem lift_square {m : ℕ} (base : normal m) (mark : Fin m → Fin m → Fin 3)
    (cols : ∀ j c, ∑ i : Fin m, ∑ b : Fin 2, digit (mark i j) b c = 3*m)
    (mainD : ∑ i : Fin m, ∑ b : Fin 2, digit (mark i i) b b = 3*m)
    (backD : ∑ i : Fin m, ∑ b : Fin 2, digit (mark i (Fin.rev i)) b (Fin.rev b) = 3*m) :
    normal (m*2) := by
  obtain ⟨B,s,ltb,inj,hr,hc,hd,ha⟩ := base
  let T (u v : Fin m × Fin 2) := 4*B u.1 v.1 + digit (mark u.1 v.1) u.2 v.2
  let N (u v : Fin (m*2)) := T (idx.symm u) (idx.symm v)
  have eq (i j : Fin m) (b c : Fin 2) : N (idx (i,b)) (idx (j,c)) = 4*B i j+digit (mark i j) b c := by
    simp [N,T]
  refine ⟨N,8*s+3*m,?_,?_,?_,?_,?_,?_⟩
  · intro x y
    have h := ltb (idx.symm x).1 (idx.symm y).1
    have z := digit_lt (mark (idx.symm x).1 (idx.symm y).1) (idx.symm x).2 (idx.symm y).2
    dsimp only [N,T]
    nlinarith
  · rintro ⟨x,y⟩ ⟨u,v⟩ e
    change T (idx.symm x) (idx.symm y) = T (idx.symm u) (idx.symm v) at e
    generalize ξ : idx.symm x = xx at e
    generalize η : idx.symm y = yy at e
    generalize υ : idx.symm u = uu at e
    generalize ν : idx.symm v = vv at e
    have d1 := digit_lt (mark xx.1 yy.1) xx.2 yy.2
    have d2 := digit_lt (mark uu.1 vv.1) uu.2 vv.2
    dsimp only [T] at e
    have high : B xx.1 yy.1=B uu.1 vv.1 := by omega
    have ehi : (xx.1,yy.1)=(uu.1,vv.1) := inj (show B xx.1 yy.1=B uu.1 vv.1 from high)
    have h1 := congrArg Prod.fst ehi
    have h2 := congrArg Prod.snd ehi
    change xx.1=uu.1 at h1
    change yy.1=vv.1 at h2
    have low : digit (mark uu.1 vv.1) xx.2 yy.2 = digit (mark uu.1 vv.1) uu.2 vv.2 := by
      rw [h1,h2] at e
      omega
    have elo : (xx.2,yy.2)=(uu.2,vv.2) := digit_inj _ (show digit _ xx.2 yy.2=digit _ uu.2 vv.2 from low)
    apply Prod.ext
    · apply idx.symm.injective
      rw [ξ,υ]
      exact Prod.ext h1 (congrArg Prod.fst elo)
    · apply idx.symm.injective
      rw [η,ν]
      have e2 := congrArg (fun w : Fin 2 × Fin 2 => w.2) elo
      exact Prod.ext h2 e2
  · intro x
    obtain ⟨⟨i,b⟩,rfl⟩ := idx.surjective x
    rw [split_sum];simp_rw [eq,Finset.sum_add_distrib,Fin.sum_univ_two (fun _ : Fin 2 => 4 * B i _)]
    simp_rw [digit_row]
    rw [Finset.sum_add_distrib,←Finset.mul_sum]
    simp [hr]; ring
  · intro y
    obtain ⟨⟨j,c⟩,rfl⟩ := idx.surjective y
    rw [split_sum];simp_rw [eq,Finset.sum_add_distrib,Fin.sum_univ_two (fun _ : Fin 2 => 4*B _ j)]
    rw [Finset.sum_add_distrib,cols,←Finset.mul_sum,hc]
    ring
  · rw [split_sum];simp_rw [eq,Finset.sum_add_distrib,Fin.sum_univ_two (fun _ : Fin 2 => 4*B _ _)]
    rw [Finset.sum_add_distrib,mainD,←Finset.mul_sum,hd]
    ring
  · rw [split_sum];simp_rw [rev_idx,eq,Finset.sum_add_distrib,Fin.sum_univ_two (fun _ : Fin 2 => 4*B _ _)]
    rw [Finset.sum_add_distrib,backD,←Finset.mul_sum,ha]
    ring

private def stripe (a b : ℕ) {m : ℕ} (i : Fin m) : Fin 3 := if i.val<a then 0 else if i.val<a+b then 1 else 2

private theorem stripe_sum (a b c : ℕ) {m : ℕ} (tot : m=a+b+c) (v : Fin 3 → ℕ) :
    ∑ i : Fin m, v (stripe a b i) = a*v 0+b*v 1+c*v 2 := by
  subst m
  let f (i : ℕ) := v (if i<a then 0 else if i<a+b then 1 else 2)
  change ∑ i : Fin (a+b+c), f i.val = _
  rw [Fin.sum_univ_eq_sum_range,Finset.sum_range_add,Finset.sum_range_add]
  have first : (∑ x∈range a,f x)=a*v 0 := by
    calc
      _ = ∑ _∈range a, v 0 := sum_congr rfl (fun i hi => by simp [f,mem_range.mp hi])
      _ = _ := by simp
  have second : (∑ x∈range b,f (a+x))=b*v 1 := by
    calc
      _ = ∑ _∈range b, v 1 := sum_congr rfl (fun i hi => by
        have ih := mem_range.mp hi
        simp [f,show ¬a+i<a by omega,show a+i<a+b by omega])
      _ = _ := by simp
  have third : (∑ x∈range c,f (a+b+x))=c*v 2 := by
    calc
      _ = ∑ _∈range c, v 2 := sum_congr rfl (fun i _ => by
        simp [f,show ¬a+b+i<a by omega,show ¬a+b+i<a+b by omega])
      _ = _ := by simp
  rw [first,second,third]

private def colWt (c : Fin 2) (z : Fin 3) := ∑ b : Fin 2, digit z b c
private def diaWt (z : Fin 3) := ∑ b : Fin 2, digit z b b
private def antWt (z : Fin 3) := ∑ b : Fin 2, digit z b (Fin.rev b)

private theorem even_double {k : ℕ} (base : normal (2*k)) : normal (2*k*2) := by
  let mark (i _j : Fin (2*k)) := stripe k 0 i
  apply lift_square base mark
  · intro j c
    change ∑ i : Fin (2*k), colWt c (stripe k 0 i)=3*(2*k)
    rw [stripe_sum k 0 k (by omega)]
    fin_cases c <;> simp [colWt,Fin.sum_univ_two,digit] <;> omega
  · change ∑ i : Fin (2*k), diaWt (stripe k 0 i)=3*(2*k)
    rw [stripe_sum k 0 k (by omega)]
    simp [diaWt,Fin.sum_univ_two,digit];omega
  · change ∑ i : Fin (2*k), antWt (stripe k 0 i)=3*(2*k)
    rw [stripe_sum k 0 k (by omega)]
    have eq0 : antWt 0=1 := by decide
    have eq2 : antWt 2=5 := by decide
    simp [eq0,eq2];omega

private theorem odd_double {k : ℕ} (pos : 1 ≤ k) (base : normal (2*k+1)) : normal ((2*k+1)*2) := by
  let mid : Fin (2*k+1) := ⟨k,by omega⟩
  let nxt : Fin (2*k+1) := ⟨k+1,by omega⟩
  let perm (j : Fin (2*k+1)) := if j=mid then Equiv.swap mid nxt else Equiv.refl _
  let mark (i j : Fin (2*k+1)) := stripe (k+1) 1 ((perm j) i)
  have all (v : Fin 3 → ℕ) (j : Fin (2*k+1)) :
      ∑ i : Fin (2*k+1), v (mark i j) = (k+1)*v 0+1*v 1+(k-1)*v 2 := by
    change ∑ i : Fin (2*k+1), (fun z => v (stripe (k+1) 1 z)) ((perm j) i) = _
    exact (Equiv.sum_comp (perm j) (fun z => v (stripe (k+1) 1 z))).trans (stripe_sum (k+1) 1 (k-1) (by omega) v)
  have midrev : mid.rev=mid := Fin.ext (by change (2*k+1)-(k+1)=k;omega)
  have diag (i j : Fin (2*k+1)) (iff : j=mid ↔ i=mid) : mark i j=stripe k 2 i := by
    by_cases eq : i=mid
    · subst i
      have h : j=mid := iff.mpr rfl
      simp [mark,perm,h,Equiv.swap_apply_left,mid,nxt,stripe]
    · have h : j≠mid := fun bad => eq (iff.mp bad)
      have ni : i.val≠k := fun v => eq (Fin.ext v)
      dsimp only [mark,perm];rw [if_neg h]
      change (if i.val<k+1 then (0:Fin 3) else if i.val<(k+1)+1 then 1 else 2) =
        (if i.val<k then (0:Fin 3) else if i.val<k+2 then 1 else 2)
      simp only [show (i.val<k+1 ↔ i.val<k) by omega,show k+1+1=k+2 by omega]
  apply lift_square base mark
  · intro j c
    change ∑ i : Fin (2*k+1), colWt c (mark i j)=_
    rw [all]
    fin_cases c <;> simp [colWt,Fin.sum_univ_two,digit] <;> omega
  · change ∑ i : Fin (2*k+1), diaWt (mark i i)=_
    simp_rw [fun i => diag i i Iff.rfl]
    rw [stripe_sum k 2 (k-1) (by omega)]
    simp [diaWt,Fin.sum_univ_two,digit];omega
  · change ∑ i : Fin (2*k+1), antWt (mark i (Fin.rev i))=_
    have sym (i : Fin (2*k+1)) : i.rev=mid ↔ i=mid := by
      constructor
      · intro h; rw [←Fin.rev_rev i,h,midrev]
      · rintro rfl;exact midrev
    simp_rw [fun i => diag i i.rev (sym i)]
    rw [stripe_sum k 2 (k-1) (by omega)]
    have v0 : antWt 0=1 := by decide
    have v1 : antWt 1=4 := by decide
    have v2 : antWt 2=5 := by decide
    rw [v0,v1,v2];omega
/- The odd-order base is adapted from @ptc-prover-bot (agent S3b),
   Left to Solve PR #102898, commit 08cf5873d6cfb7081580253afb0f065b86c62a26.
   Used under Apache-2.0. The doubling construction and induction below are new here. -/
lemma sum_inj (n : ℕ) (f : Fin n → ℕ) (hlt : ∀ j, f j < n) (hinj : Function.Injective f) :
    ∑ j, f j = ∑ j : Fin n, (j : ℕ) := by
  let g : Fin n → Fin n := fun j => ⟨f j, hlt j⟩
  have hg : Function.Injective g := fun a b h => hinj (congrArg Fin.val h)
  have hb := Finite.injective_iff_bijective.mp hg
  exact Equiv.sum_comp (Equiv.ofBijective g hb) (fun j => (j : ℕ))

lemma sum_id (n m : ℕ) (hn : n = 2 * m + 1) : ∑ j : Fin n, (j : ℕ) = n * m := by
  rw [Fin.sum_univ_eq_sum_range (fun j => j) n]
  have h := Finset.sum_range_id_mul_two n
  have h2 : n - 1 = 2 * m := by omega
  rw [h2] at h
  have h3 : (∑ i ∈ Finset.range n, i) * 2 = (n * m) * 2 := by rw [h]; ring
  omega

lemma mod_inj {n c x y : ℕ} (hx : x < n) (hy : y < n) (h : (c + x) % n = (c + y) % n) : x = y := by
  have h' : x ≡ y [MOD n] := Nat.ModEq.add_left_cancel' c h
  unfold Nat.ModEq at h'
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h'

lemma mod_inj2 {n c x y : ℕ} (ho : Odd n) (hx : x < n) (hy : y < n)
    (h : (c + 2 * x) % n = (c + 2 * y) % n) : x = y := by
  have h' : 2 * x ≡ 2 * y [MOD n] := Nat.ModEq.add_left_cancel' c h
  have hc : n.gcd 2 = 1 := Nat.coprime_two_right.mpr ho
  have h'' := Nat.ModEq.cancel_left_of_coprime hc h'
  unfold Nat.ModEq at h''
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h''

lemma L1 (n c : ℕ) (hn : 0 < n) : ∑ j : Fin n, (c + (j : ℕ)) % n = ∑ j : Fin n, (j : ℕ) :=
  sum_inj n (fun j => (c + (j : ℕ)) % n) (fun j => Nat.mod_lt _ hn)
    (fun a b h => Fin.ext (mod_inj a.isLt b.isLt h))

lemma L2 (n c : ℕ) (hn : 0 < n) (ho : Odd n) :
    ∑ j : Fin n, (c + 2 * (j : ℕ)) % n = ∑ j : Fin n, (j : ℕ) :=
  sum_inj n (fun j => (c + 2 * (j : ℕ)) % n) (fun j => Nat.mod_lt _ hn)
    (fun a b h => Fin.ext (mod_inj2 ho a.isLt b.isLt h))

lemma L3 (n c : ℕ) (hn : 0 < n) :
    ∑ j : Fin n, (c + (n - 1 - (j : ℕ))) % n = ∑ j : Fin n, (j : ℕ) :=
  sum_inj n (fun j => (c + (n - 1 - (j : ℕ))) % n) (fun j => Nat.mod_lt _ hn)
    (fun a b h => by
      have ha := a.isLt
      have hb := b.isLt
      have := mod_inj (show n - 1 - (a : ℕ) < n by omega) (show n - 1 - (b : ℕ) < n by omega) h
      exact Fin.ext (by have := a.isLt; have := b.isLt; omega))

lemma digits_inj {n u v u' v' : ℕ} (hu : u < n) (hv : v < n) (hu' : u' < n) (hv' : v' < n)
    (h : n * u + v = n * u' + v') : u = u' ∧ v = v' := by
  have hn : 0 < n := by omega
  have h1 : (n * u + v) / n = u := by rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hv]; simp
  have h2 : (n * u' + v') / n = u' := by rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hv']; simp
  have h3 : (n * u + v) % n = v := by rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hv
  have h4 : (n * u' + v') % n = v' := by rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hv'
  constructor
  · rw [← h1, ← h2, h]
  · rw [← h3, ← h4, h]

lemma zmod_inj (n m : ℕ) (hn : n = 2 * m + 1) (i j i' j' : ℕ) (hi : i < n) (hj : j < n) (hi' : i' < n)
    (hj' : j' < n) (hu : (i + j + m + 1) % n = (i' + j' + m + 1) % n)
    (hv : (i + m + (n - j)) % n = (i' + m + (n - j')) % n) : i = i' ∧ j = j' := by
  have hu2 := (ZMod.natCast_eq_natCast_iff' _ _ n).mpr hu
  have hv2 := (ZMod.natCast_eq_natCast_iff' _ _ n).mpr hv
  push_cast [Nat.cast_sub hj.le, Nat.cast_sub hj'.le, ZMod.natCast_self] at hu2 hv2
  have h0 : ((2 * m + 1 : ℕ) : ZMod n) = 0 := by rw [← hn]; exact ZMod.natCast_self n
  push_cast at h0
  have hii : (i : ZMod n) = i' := by
    linear_combination ((m : ZMod n) + 1) * hu2 + ((m : ZMod n) + 1) * hv2 - ((i : ZMod n) - i') * h0
  have hjj : (j : ZMod n) = j' := by linear_combination hu2 - hii
  have e1 := (ZMod.natCast_eq_natCast_iff' _ _ n).mp hii
  have e2 := (ZMod.natCast_eq_natCast_iff' _ _ n).mp hjj
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] at e1
  rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at e2
  exact ⟨e1, e2⟩

/-- The index magic square. -/
private def sq (n m : ℕ) (i j : Fin n) : ℕ :=
  n * (((i : ℕ) + j + m + 1) % n) + ((i : ℕ) + m + (n - j)) % n

theorem odd_magic (n m : ℕ) (hn : n = 2 * m + 1) :
    (∀ i j, sq n m i j < n ^ 2) ∧ Function.Injective (fun c : Fin n × Fin n => sq n m c.1 c.2) ∧
      IsMagic n (sq n m) (n * (n * m) + n * m) := by
  have hpos : 0 < n := by omega
  have ho : Odd n := ⟨m, hn⟩
  have hS := sum_id n m hn
  have hlt : ∀ x : ℕ, x % n < n := fun x => Nat.mod_lt _ hpos
  refine ⟨fun i j => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold sq
    have h1 := hlt ((i : ℕ) + j + m + 1)
    have h2 := hlt ((i : ℕ) + m + (n - j))
    calc n * (((i : ℕ) + j + m + 1) % n) + ((i : ℕ) + m + (n - j)) % n
        < n * (((i : ℕ) + j + m + 1) % n) + n := Nat.add_lt_add_left h2 _
      _ = n * ((((i : ℕ) + j + m + 1) % n) + 1) := by ring
      _ ≤ n * n := Nat.mul_le_mul_left n h1
      _ = n ^ 2 := by ring
  · rintro ⟨i, j⟩ ⟨i', j'⟩ h
    simp only [sq] at h
    obtain ⟨hu, hv⟩ := digits_inj (hlt _) (hlt _) (hlt _) (hlt _) h
    obtain ⟨e1, e2⟩ := zmod_inj n m hn i j i' j' i.isLt j.isLt i'.isLt j'.isLt hu hv
    exact Prod.ext (Fin.ext e1) (Fin.ext e2)
  · intro i
    have e : ∀ j : Fin n, sq n m i j =
        n * (((i : ℕ) + m + 1 + j) % n) + (((i : ℕ) + m + 1) + (n - 1 - (j : ℕ))) % n := by
      intro j
      unfold sq
      have := j.isLt
      rw [show (i : ℕ) + j + m + 1 = (i : ℕ) + m + 1 + j by ring,
        show (i : ℕ) + m + (n - j) = ((i : ℕ) + m + 1) + (n - 1 - (j : ℕ)) by omega]
    simp only [e]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, L1 n _ hpos, L3 n _ hpos, hS]
  · intro j
    have e : ∀ i : Fin n, sq n m i j =
        n * (((j : ℕ) + m + 1 + i) % n) + (((n - j) + m) + (i : ℕ)) % n := by
      intro i
      unfold sq
      rw [show (i : ℕ) + j + m + 1 = (j : ℕ) + m + 1 + i by ring,
        show (i : ℕ) + m + (n - j) = ((n - j) + m) + (i : ℕ) by ring]
    simp only [e]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, L1 n _ hpos, L1 n _ hpos, hS]
  · have e : ∀ i : Fin n, sq n m i i = n * ((m + 1 + 2 * (i : ℕ)) % n) + m := by
      intro i
      unfold sq
      have := i.isLt
      rw [show (i : ℕ) + i + m + 1 = m + 1 + 2 * (i : ℕ) by ring,
        show (i : ℕ) + m + (n - i) = m + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (show m < n by omega)]
    simp only [e]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, L2 n _ hpos ho, hS, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · have e : ∀ i : Fin n, sq n m i (Fin.rev i) = n * m + (m + 1 + 2 * (i : ℕ)) % n := by
      intro i
      unfold sq
      have := i.isLt
      rw [Fin.val_rev, show (i : ℕ) + (n - (i + 1)) + m + 1 = m + n by omega,
        show (i : ℕ) + m + (n - (n - (i + 1))) = m + 1 + 2 * (i : ℕ) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show m < n by omega)]
    simp only [e]
    rw [Finset.sum_add_distrib, L2 n _ hpos ho, hS, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]


private theorem base_four : normal 4 := by
  let m : Fin 4 → Fin 4 → ℕ := fun i j =>
    let a := 4*i.val+j.val
    if i.val=j.val ∨ i.val+j.val=3 then 15-a else a
  exact ⟨m,30,by decide,by decide,by unfold IsMagic; decide⟩

/-- Every order at least three has a normal square. Odd orders provide
the bases. Doubling uses balanced L/X blocks for an even half and the
central L/U exchange for an odd half. -/
theorem normal_all (n : ℕ) (hn : 3 ≤ n) : normal n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd n with ⟨m,em⟩|⟨k,ok⟩
    · have nm : n=m*2 := by omega
      by_cases small : m=2
      · simpa only [show n=4 by omega] using base_four
      have hm : 3 ≤ m := by omega
      have b := ih m (by omega) hm
      rcases Nat.even_or_odd m with ⟨k,ek⟩|⟨k,ok⟩
      · have em' : m=2*k := by omega
        rw [nm,em']
        apply even_double
        rwa [←em']
      · have om : m=2*k+1 := by omega
        rw [nm,om]
        apply odd_double (by omega)
        rwa [←om]
    · exact ⟨sq n k,_,odd_magic n k ok⟩

/-- Green–Tao, isolated from the square construction. This statement has a
published external Lean development in plby/lean-proofs at commit
1268917deaaaa0d674f651287027baa26cea9920, module Wikipedia.GreenTao. -/
def H1 : Prop := ∀ L : ℕ, ∃ p d : ℕ, 0 < d ∧ ∀ k < L, (p+k*d).Prime

/-- Construction of the required index arrays for all even orders. -/
def H2 : Prop := ∀ n : ℕ, 4 ≤ n → Even n → normal n

theorem even_orders : H2 := fun n hn _ => normal_all n (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a269904_R1.H2 := fun primes squares => ⟨primes,squares⟩

end OMA.R_oeis_a269904_R1_H2_R1

