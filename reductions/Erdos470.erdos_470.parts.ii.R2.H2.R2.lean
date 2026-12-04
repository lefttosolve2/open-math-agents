import OMAReductions.R_Erdos470_erdos_470_parts_ii_R2
import Mathlib

/-! An explicit larger prime partner for the primitive weird-number problem.
For an admissible smaller prime, the quotient determines a candidate whose
abundance always lies in the required interval. Counting prime powers in
this one-variable family is enough. The contribution of proper powers is
bounded unconditionally. The final section independently strengthens the
finite sieve for the companion tangent family on the project board. -/
-- Credit: @ordinarybob
namespace OMA.R_Erdos470_erdos_470_parts_ii_R2_H2_R2
open Finset

private def smaller (A d : ℕ) := A-1+d
private def partner (A d : ℕ) := A-1 + A*(A-2)/d
private def candidates (A : ℕ) : Finset ℕ :=
  ((range (A+1)).filter fun d => 2 ∣ d ∧ A ≤ 2*d ∧ d ≤ A-2 ∧ (smaller A d).Prime).image (partner A)

private def cap (X S C : ℕ) := (S+1)+(C+1)*(Nat.log 2 X+1)

private theorem exact_window {A d : ℕ} (low : 4 ≤ A) (ev : 2 ∣ A)
    (de : 2 ∣ d) (half : A ≤ 2*d) (high : d ≤ A-2) :
    let p := partner A d
    let q := smaller A d
    A < q ∧ q < p ∧ p ≤ 3*A ∧
    (A-1)*(p+1)*(q+1)= A*p*q+A+(A*(A-2)%d) ∧ A+(A*(A-2)%d)<q := by
  obtain ⟨x,hx⟩ : ∃ x, A=x+2 := ⟨A-2,by omega⟩
  subst A
  simp only [Nat.add_sub_cancel] at high ⊢
  let b := (x+2)*x/d
  let u := (x+2)*x%d
  have dp : 0<d := by omega
  have dn : 2 ≤ d := by omega
  have be : x+2 ≤ b := (Nat.le_div_iff_mul_le dp).mpr (Nat.mul_le_mul_left (x+2) high)
  have ub : b < 2*(x+2) := by
    apply (Nat.div_lt_iff_lt_mul dp).mpr
    calc
      (x+2)*x < (x+2)*(x+2) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      _ ≤ 2*(x+2)*d := by simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_left (x+2) half
  have du : u < d := Nat.mod_lt _ dp
  have bal : u+d*b=(x+2)*x := Nat.mod_add_div _ _
  have ud : 2∣u := by
    have et : 2 ∣ (x+2)*x := dvd_mul_of_dvd_left ev _
    have eb : 2 ∣ d*b := dvd_mul_of_dvd_left de _
    exact (Nat.dvd_add_left eb).mp (bal.symm ▸ et)
  change x+2 < smaller (x+2) d ∧ smaller (x+2) d < partner (x+2) d ∧
    partner (x+2) d ≤ 3*(x+2) ∧ _
  have eqs : smaller (x+2) d=x+1+d := by unfold smaller;omega
  have eqp : partner (x+2) d=x+1+b := by simp [partner,b]
  rw [eqs,eqp]
  have v : x+2-1=x+1 := by omega
  rw [v]
  change _ ∧ _ ∧ _ ∧ _ = _ + u ∧ _ + u < _
  refine ⟨by omega,by omega,by omega,?_,by omega⟩
  nlinarith only [bal]

private theorem value_bound {A p : ℕ} (ge : 4 ≤ A) (ev : 2 ∣ A) (mem : p ∈ candidates A) :
    1 ≤ p ∧ p ≤ 3*A := by
  obtain ⟨d,hd,rfl⟩ := mem_image.mp mem
  obtain ⟨de,half,high,_⟩ := (mem_filter.mp hd).2
  have w := exact_window ge ev de half high
  exact ⟨by dsimp only at w;omega,w.2.2.1⟩

/-- Count prime-power values of the unique larger partner in the upper half of
the smaller-prime interval. Distinct values are counted once. -/
def H1 : Prop := ∀ K : ℕ, ∃ k S C : ℕ, K ≤ k ∧ 1 ≤ k ∧
  let A := 2^(k+1)
  3*A < (S+1)^2 ∧ 3*A < (C+1)^3 ∧
    cap (3*A) S C < ((candidates A).filter IsPrimePow).card

/-- The exceptional proper prime powers up to X fit into one list of squares
and a bounded rectangle of bases and exponents for powers of degree at least three. -/
def H2 : Prop := ∀ X S C : ℕ, X < (S+1)^2 → X < (C+1)^3 →
  ((Icc 1 X).filter (fun v => IsPrimePow v ∧ ¬v.Prime)).card ≤ cap X S C

theorem proper_power_bound : H2 := by
  classical
  intro X S C sq cu
  let B := (range (S+1)).image (fun t : ℕ => t^2)
  let T := (range (C+1)) ×ˢ (range (Nat.log 2 X+1))
  let D := T.image (fun z : ℕ × ℕ => z.1^z.2)
  have sub : (Icc 1 X).filter (fun v => IsPrimePow v ∧ ¬v.Prime) ⊆ B ∪ D := by
    intro v hv
    obtain ⟨vx,vpow,vno⟩ := mem_filter.mp hv
    have upper := (mem_Icc.mp vx).2
    obtain ⟨p,e,pp,ep,he⟩ := (isPrimePow_nat_iff v).mp vpow
    have eu : p^e ≤ X := by simpa [he] using upper
    have ee : 2 ≤ e := by
      by_contra! small; have eq : e=1 := by omega
      rw [eq,pow_one] at he;exact vno (he ▸ pp)
    by_cases e2 : e=2
    · apply mem_union.mpr;left
      apply mem_image.mpr;refine ⟨p,mem_range.mpr ?_,?_⟩
      · by_contra! h
        have zz := Nat.pow_le_pow_left h 2
        rw [e2] at eu;omega
      · simpa [e2] using he
    · apply mem_union.mpr;right
      apply mem_image.mpr;refine ⟨(p,e),mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr ?_⟩,he⟩
      · change p < C+1
        by_contra! h
        have z := Nat.pow_le_pow_left h 3
        have z' := Nat.pow_le_pow_right pp.pos (by omega : 3 ≤ e)
        omega
      · have l := Nat.le_log_of_pow_le (by decide : 1<2) ((Nat.pow_le_pow_left pp.two_le e).trans eu)
        omega
  calc
    _ ≤ (B ∪ D).card := card_le_card sub
    _ ≤ B.card + D.card := card_union_le _ _
    _ ≤ (range (S+1)).card + T.card := Nat.add_le_add card_image_le card_image_le
    _ = cap X S C := by simp [T, cap]

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_parts_ii_R2.H2 := by
  classical
  intro h1 h2 K
  obtain ⟨k,S,C,hk,kpos,sq,cu,count⟩ := h1 K
  let A := 2^(k+1)
  have ge : 4 ≤ A := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤k+1)
  have ev : 2 ∣ A := by dsimp [A];rw [pow_succ];exact dvd_mul_left _ _
  obtain ⟨p,hp,ppr⟩ : ∃ p ∈ candidates A, p.Prime := by
    by_contra! no
    have sub : (candidates A).filter IsPrimePow ⊆ (Icc 1 (3*A)).filter (fun v => IsPrimePow v ∧ ¬v.Prime) := by
      intro v hv
      obtain ⟨hm,he⟩:=mem_filter.mp hv
      exact mem_filter.mpr ⟨mem_Icc.mpr (value_bound ge ev hm),he,no v hm⟩
    exact (Nat.not_lt_of_ge ((card_le_card sub).trans (h2 _ _ _ sq cu))) count
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
  obtain ⟨de,half,high,qpr⟩ := (mem_filter.mp hd).2
  obtain ⟨hq,order,_,bal,rem_lt⟩ := exact_window ge ev de half high
  refine ⟨k,partner A d,smaller A d,hk,ppr,qpr,hq.trans order,hq,order.ne',?_,?_,?_⟩
  · change A*partner A d*smaller A d < (A-1)*(partner A d+1)*(smaller A d+1)
    omega
  · change (A-1)*(partner A d+1)*(smaller A d+1) < A*partner A d*smaller A d+smaller A d
    omega
  · change A ≤ ((_ - A*_ * _) % partner A d)
    have eq : (A-1)*(partner A d+1)*(smaller A d+1)-A*partner A d*smaller A d=A+A*(A-2)%d := by omega
    rw [eq,Nat.mod_eq_of_lt (rem_lt.trans order)]; omega

/-! ## Uniform sieve for the tangent family
The forms below are the tangent family already recorded on the Erdős 470
team board. The discrepancy estimate and its bound for arbitrary sets of
primes apply to that family independently of the quotient construction. -/
namespace TangentSieve
open Finset
open scoped BigOperators
private def row (h : ℕ) (S : Finset ℕ) (bad : ℕ → Finset ℕ) (d a : ℕ) : ℚ :=
  ∑ t ∈ range h, if t ≡ a [MOD d] ∧ ∀ r ∈ S, t%r ∉ bad r then 1 else 0

private def dens (S : Finset ℕ) (bad : ℕ → Finset ℕ) : ℚ :=
  ∏ r ∈ S, (1 - ((bad r).card:ℚ)/r)

private theorem row_base (h d a : ℕ) (hd : 0 < d) (bad : ℕ → Finset ℕ) :
    |row h ∅ bad d a - (h:ℚ)/d| ≤ 1 := by
  have eqn : row h ∅ bad d a = (h.count (· ≡ a [MOD d]):ℚ) := by
    simp [row, Nat.count_eq_card_filter_range ]
  rw [eqn]
  let x : ℚ := ((h:ℚ)-(a%d:ℕ))/d
  have hv : (h.count (· ≡ a [MOD d]):ℤ)=⌈x⌉ := Nat.count_modEq_card_eq_ceil h hd a
  have hc : (h.count (· ≡ a [MOD d]):ℚ)=(⌈x⌉:ℤ) := by exact_mod_cast hv
  rw [hc]
  have hfrac : (0:ℚ)≤(a%d:ℕ)/(d:ℚ) := by positivity
  have hfrac' : ((a%d:ℕ):ℚ)/(d:ℚ)<1 := by
    rw [div_lt_one (by positivity : (0:ℚ)<d)]
    exact_mod_cast Nat.mod_lt a hd
  have lo := Int.le_ceil x
  have hi := Int.ceil_lt_add_one x
  have xd : x = (h:ℚ)/d - (a%d:ℕ)/(d:ℚ) := sub_div _ _ _
  rw [abs_le];rw [xd] at lo hi ⊢;constructor <;> linarith

private theorem crt_iff {d r a v t : ℕ} (hc : d.Coprime r) (hv : v < r) :
    t ≡ Nat.chineseRemainder hc a v [MOD d*r] ↔ t ≡ a [MOD d] ∧ t%r=v := by
  let c := Nat.chineseRemainder hc a v
  have h := Nat.modEq_and_modEq_iff_modEq_mul (a:=t) (b:=(c:ℕ)) hc
  change t ≡ (c:ℕ) [MOD d*r] ↔ _
  rw [←h]
  constructor
  · rintro ⟨x,y⟩
    refine ⟨x.trans c.prop.1,?_⟩
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hv] using y.trans c.prop.2
  · rintro ⟨x,y⟩
    have z : t ≡ v [MOD r] := by simpa [Nat.ModEq, Nat.mod_eq_of_lt hv] using y
    exact ⟨x.trans c.prop.1.symm,z.trans c.prop.2.symm⟩

private theorem row_insert {h d a r : ℕ} {S : Finset ℕ} {bad : ℕ → Finset ℕ}
    (hc : d.Coprime r) (hv : ∀ v ∈ bad r, v < r) :
    row h (insert r S) bad d a =
      row h S bad d a - ∑ v ∈ bad r, row h S bad (d*r) (Nat.chineseRemainder hc a v) := by
  unfold row
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  classical
  by_cases live : t ≡ a [MOD d] ∧ ∀ l ∈ S, t%l ∉ bad l
  · have eqv (v) (hm : v ∈ bad r) :
        (t ≡ Nat.chineseRemainder hc a v [MOD d*r] ∧ ∀ l ∈ S, t%l ∉ bad l) ↔ v=t%r := by
      rw [crt_iff hc (hv v hm)]
      exact ⟨fun h => h.1.2.symm, fun e => ⟨⟨live.1,e.symm⟩,live.2⟩⟩
    have sm : (∑ v ∈ bad r, if t ≡ Nat.chineseRemainder hc a v [MOD d*r] ∧
        ∀ l ∈ S, t%l ∉ bad l then (1:ℚ) else 0) =
        ∑ v ∈ bad r, if v=t%r then (1:ℚ) else 0 :=
      sum_congr rfl (fun v hm => if_congr (eqv v hm) rfl rfl)
    rw [sm]
    rw [if_pos live]
    by_cases hit : t%r ∈ bad r
    · have fail : ¬ (t ≡ a [MOD d] ∧ ∀ l ∈ insert r S, t%l ∉ bad l) :=
        fun h => h.2 r (mem_insert_self ..) hit
      rw [if_neg fail]; simp [hit]
    · have yes : t ≡ a [MOD d] ∧ ∀ l ∈ insert r S, t%l ∉ bad l :=
        ⟨live.1,fun l hl => by rcases mem_insert.mp hl with e|e; subst l;exact hit;exact live.2 _ e⟩
      rw [if_pos yes]; simp [hit]
  · have no (v) (hm : v ∈ bad r) :
        ¬ (t ≡ Nat.chineseRemainder hc a v [MOD d*r] ∧ ∀ l ∈ S, t%l ∉ bad l) :=
      fun ⟨x,y⟩ => live ⟨((crt_iff hc (hv v hm)).mp x).1,y⟩
    have no' : ¬ (t ≡ a [MOD d] ∧ ∀ l ∈ insert r S, t%l ∉ bad l) :=
      fun ⟨x,y⟩ => live ⟨x,fun l hl => y l (mem_insert_of_mem hl)⟩
    rw [if_neg no',if_neg live, Finset.sum_eq_zero (fun v hm => if_neg (no v hm)),sub_zero]

/-- Every prescribed set of locally excluded residues has a CRT discrepancy
bound independent of the product of its moduli. -/
theorem discrepancy (h : ℕ) (bad : ℕ → Finset ℕ) (S : Finset ℕ)
    (pr : ∀ r ∈ S, Nat.Prime r) (bd : ∀ r ∈ S, (bad r).card ≤ 2)
    (rs : ∀ r ∈ S, ∀ v ∈ bad r, v < r) (d a : ℕ) (hd : 0 < d)
    (co : ∀ r ∈ S, d.Coprime r) :
    |row h S bad d a - (h:ℚ)/d*dens S bad| ≤ 3 ^ S.card := by
  induction S using Finset.induction_on generalizing d a with
  | empty => simpa [dens] using row_base h d a hd bad
  | @insert r S hr ih =>
    have liftmem (s) (hs : s ∈ S) : s ∈ insert r S := Finset.mem_insert_of_mem hs
    have pp := pr r (mem_insert_self ..)
    have hc := co r (mem_insert_self ..)
    have rr := rs r (mem_insert_self ..)
    have old (d a : ℕ) (pos : 0<d) (cz : ∀ u ∈ S,d.Coprime u) :=
      ih (fun u hu => pr u (liftmem u hu)) (fun u hu => bd u (liftmem u hu))
        (fun u hu => rs u (liftmem u hu)) d a pos cz
    have h0 := old d a hd (fun u hu => co u (liftmem u hu))
    have nc (u : ℕ) (hu : u ∈ S) : (d*r).Coprime u := by
      apply (co u (liftmem u hu)).mul_left
      have up := pr u (liftmem u hu)
      exact (Nat.coprime_primes pp up).mpr (fun eq => hr (eq ▸ hu))
    have hs (v : ℕ) := old (d*r) (Nat.chineseRemainder hc a v) (Nat.mul_pos hd pp.pos) nc
    let f := fun v => row h S bad (d*r) (Nat.chineseRemainder hc a v) - (h:ℚ)/(d*r:ℕ)*dens S bad
    have hsum : |∑ v ∈ bad r, f v| ≤ (bad r).card*(3:ℚ)^S.card := by
      calc
        _ ≤ ∑ v ∈ bad r, |f v| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _v ∈ bad r, (3:ℚ)^S.card := sum_le_sum (fun v _ => hs v)
        _ = _ := by simp
    have balance : row h (insert r S) bad d a-(h:ℚ)/d*dens (insert r S) bad =
        (row h S bad d a-(h:ℚ)/d*dens S bad)-∑ v ∈ bad r, f v := by
      rw [row_insert hc rr]
      simp only [f, sum_sub_distrib, sum_const, nsmul_eq_mul]
      rw [show dens (insert r S) bad=(1-((bad r).card:ℚ)/r)*dens S bad by simp [dens,hr]]
      push_cast
      have dz : (d:ℚ)≠0 := by positivity
      have rz : (r:ℚ)≠0 := by exact_mod_cast pp.ne_zero
      field_simp; ring
    rw [balance,Finset.card_insert_of_notMem hr,pow_succ]
    have bound : ((bad r).card:ℚ) ≤ 2 := by exact_mod_cast bd r (mem_insert_self ..)
    exact (abs_sub _ _).trans (by nlinarith [hsum,h0,mul_le_mul_of_nonneg_right bound (show (0:ℚ) ≤ 3^S.card by positivity)])

private noncomputable def excluded (h r : ℕ) : Finset ℕ :=
  if r=2 then ∅ else
    {((1-96*(h:ZMod r)^2)*(2:ZMod r)⁻¹).val,
     ((192*(h:ZMod r)^2-5)*(8:ZMod r)⁻¹).val}

private theorem excl_count (h r : ℕ) : (excluded h r).card ≤ 2 := by
  unfold excluded
  split
  · simp
  · apply (Finset.card_insert_le ..).trans; simp

private theorem excl_frac (h r : ℕ) (pp : r.Prime) : ((excluded h r).card:ℚ)/r ≤ 1/2 := by
  by_cases e : r=2
  · subst r; simp [excluded]
  by_cases u : r=3
  · subst r
    have hi (x : ZMod 3) : (1-96*x^2)*(2:ZMod 3)⁻¹=(192*x^2-5)*(8:ZMod 3)⁻¹ := by
      rw [show (96:ZMod 3)=0 by decide, show (192:ZMod 3)=0 by decide, show (8:ZMod 3)=2 by decide]
      simp only [zero_mul,sub_zero,zero_sub,show -(5:ZMod 3)=1 by decide]
    rw [excluded,if_neg (by decide), hi,Finset.insert_eq_of_mem (Finset.mem_singleton_self _),Finset.card_singleton]
    norm_num
  have above : 4≤r := by have := pp.two_le;omega
  rw [div_le_iff₀ (show (0:ℚ)<r by exact_mod_cast pp.pos)]
  have cc : ((excluded h r).card:ℚ)≤2 := by exact_mod_cast excl_count h r
  have aa : (4:ℚ)≤r := by exact_mod_cast above
  linarith

private theorem avoid_iff (h r t : ℕ) (pp : r.Prime) :
    t%r ∉ excluded h r ↔
      (96*(h:ZMod r)^2-1+2*t ≠ 0 ∧ 192*(h:ZMod r)^2-5-8*t ≠ 0) := by
  by_cases e : r=2
  · subst r
    have hi (x y : ZMod 2) : 96*x^2-1+2*y≠0 ∧ 192*x^2-5-8*y≠0 := by
      rw [show (96:ZMod 2)=0 by decide, show (192:ZMod 2)=0 by decide,
        show (2:ZMod 2)=0 by decide, show (8:ZMod 2)=0 by decide,show (5:ZMod 2)=1 by decide]
      simp
    simpa [excluded] using hi (h:ZMod 2) (t:ZMod 2)
  letI : Fact r.Prime := ⟨pp⟩
  have h2 : (2:ZMod r)≠0 := by
    change ((2:ℕ):ZMod r)≠0
    intro z;have dv := (ZMod.natCast_eq_zero_iff 2 r).mp z
    have := Nat.le_of_dvd (by decide : 0<2) dv; have := pp.two_le; omega
  have h8 : (8:ZMod r)≠0 := by
    rw [show (8:ZMod r)=2^3 by norm_num];exact pow_ne_zero _ h2
  have one : ((t:ZMod r)=(1-96*(h:ZMod r)^2)*(2:ZMod r)⁻¹) ↔ 96*(h:ZMod r)^2-1+2*t=0 := by
    rw [←div_eq_mul_inv, eq_div_iff h2];constructor <;> intro z <;> linear_combination z
  have two : ((t:ZMod r)=(192*(h:ZMod r)^2-5)*(8:ZMod r)⁻¹) ↔ 192*(h:ZMod r)^2-5-8*t=0 := by
    rw [←div_eq_mul_inv, eq_div_iff h8];constructor <;> intro z <;> linear_combination -z
  rw [excluded,if_neg e]
  have inj (z : ZMod r) : t%r=z.val ↔ (t:ZMod r)=z := by
    rw [←ZMod.val_natCast];exact (ZMod.val_injective r).eq_iff
  simp only [mem_insert,mem_singleton,inj,one,two,not_or]

/-- A block of 8^j offsets contains at least 4^j-3^j offsets at which neither
of the two tangent forms vanishes modulo any of j selected primes. -/
theorem many_rough_offsets (S : Finset ℕ) (pr : ∀ r ∈ S, r.Prime) :
    let h := 8^S.card
    4^S.card-3^S.card ≤ ((range h).filter (fun t => ∀ r ∈ S,
      (96*(h:ZMod r)^2-1+2*t ≠ 0 ∧ 192*(h:ZMod r)^2-5-8*t ≠ 0))).card := by
  intro h
  have vv (r) (hr : r ∈ S) (v) (hv : v ∈ excluded h r) : v < r := by
    letI : NeZero r := ⟨(pr r hr).ne_zero⟩
    unfold excluded at hv
    split at hv
    · simp at hv
    · rcases mem_insert.mp hv with eq|hm
      · subst v;apply ZMod.val_lt
      · rw [mem_singleton] at hm;subst v;apply ZMod.val_lt
  have ap := discrepancy h (excluded h) S pr (fun r _ => excl_count h r) vv 1 0 (by decide)
    (fun _ _ => Nat.coprime_one_left _)
  have hh : (1/2:ℚ)^S.card ≤ dens S (excluded h) := by
    unfold dens
    rw [←Finset.prod_const]
    apply Finset.prod_le_prod
    · intros;norm_num
    · intro r hr; linarith [excl_frac h r (pr r hr)]
  have he : row h S (excluded h) 1 0 =
      (((range h).filter (fun t => ∀ r ∈ S,
      96*(h:ZMod r)^2-1+2*t ≠ 0 ∧ 192*(h:ZMod r)^2-5-8*t ≠ 0)).card:ℚ) := by
    unfold row
    simp only [Nat.ModEq, Nat.mod_one, and_true, true_and]
    rw [←Finset.sum_filter];simp only [sum_const,nsmul_eq_mul,mul_one]
    congr 2;ext t;simp only [mem_filter]
    exact and_congr_right (fun _ => forall_congr' (fun r => forall_congr' (fun hr => avoid_iff h r t (pr r hr))))
  rw [he, Nat.cast_one, div_one,abs_le] at ap
  have mulh := mul_le_mul_of_nonneg_left hh (show (0:ℚ)≤h by positivity)
  have xid : (h:ℚ)*(1/2)^S.card=(4:ℚ)^S.card := by
    dsimp [h];push_cast;rw [←mul_pow];norm_num
  rw [xid] at mulh
  have castle : (4:ℚ)^S.card ≤ (((range h).filter (fun t => ∀ r ∈ S,
      96*(h:ZMod r)^2-1+2*t ≠ 0 ∧ 192*(h:ZMod r)^2-5-8*t ≠ 0)).card:ℚ)+3^S.card := by linarith [ap.1]
  have natle : 4^S.card ≤ ((range h).filter (fun t => ∀ r ∈ S,
      96*(h:ZMod r)^2-1+2*t ≠ 0 ∧ 192*(h:ZMod r)^2-5-8*t ≠ 0)).card+3^S.card := by exact_mod_cast castle
  omega


end TangentSieve
namespace FiniteWitness

private theorem binary {M : Type*} [Monoid M] (x : M) (n : ℕ) : x^n=npowBinRec n x := by
  induction n with
  | zero => rw [pow_zero,npowBinRec_zero]
  | succ n ih => rw [pow_succ,npowBinRec_succ,ih]

private theorem lucas {p : ℕ} (L : List ℕ) (prod : L.prod=p-1) (all : ∀ q∈L, Nat.Prime q)
    (a : ZMod p) (full : a^(p-1)=1) (test : ∀ q∈L, a^((p-1)/q)≠1) : Nat.Prime p :=
  lucas_primality p a full (fun q hq hd => test q (mem_list_primes_of_dvd_prod hq.prime
    (fun u hu => (all u hu).prime) (prod ▸ hd)))

private theorem cert_79531 : Nat.Prime 79531 := by
  apply lucas [2, 3, 5, 11, 241] (by decide) _ 2
  · rw [binary]; decide +kernel
  · simp_rw [binary]; decide +kernel
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl <;> first | decide +kernel

private theorem cert_2385931 : Nat.Prime 2385931 := by
  apply lucas [2, 3, 5, 79531] (by decide) _ 2
  · rw [binary]; decide +kernel
  · simp_rw [binary]; decide +kernel
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> first | exact cert_79531 | decide +kernel

private theorem cert_4297 : Nat.Prime 4297 := by
  apply lucas [2, 2, 2, 3, 179] (by decide) _ 5
  · rw [binary]; decide +kernel
  · simp_rw [binary]; decide +kernel
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl <;> first | decide +kernel

private theorem cert_77347 : Nat.Prime 77347 := by
  apply lucas [2, 3, 3, 4297] (by decide) _ 3
  · rw [binary]; decide +kernel
  · simp_rw [binary]; decide +kernel
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> first | exact cert_4297 | decide +kernel

private theorem cert_3833 : Nat.Prime 3833 := by
  apply lucas [2, 2, 2, 479] (by decide) _ 3
  · rw [binary]; decide +kernel
  · simp_rw [binary]; decide +kernel
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> first | decide +kernel

private theorem cert_52178904977 : Nat.Prime 52178904977 := by
  apply lucas [2, 2, 2, 2, 11, 3833, 77347] (by decide) _ 3
  · rw [binary]; decide +kernel
  · simp_rw [binary]; decide +kernel
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact cert_3833 | exact cert_77347 | decide +kernel

private theorem cert_32872710135511 : Nat.Prime 32872710135511 := by
  apply lucas [2, 3, 3, 5, 7, 52178904977] (by decide) _ 3
  · rw [binary]; decide +kernel
  · simp_rw [binary]; decide +kernel
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact cert_52178904977 | decide +kernel

private theorem cert_28533512397623549 : Nat.Prime 28533512397623549 := by
  apply lucas [2, 2, 7, 31, 32872710135511] (by decide) _ 3
  · rw [binary]; decide +kernel
  · simp_rw [binary]; decide +kernel
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl <;> first | exact cert_32872710135511 | decide +kernel

private theorem cert_399469173566729687 : Nat.Prime 399469173566729687 := by
  apply lucas [2, 7, 28533512397623549] (by decide) _ 5
  · rw [binary]; decide +kernel
  · simp_rw [binary]; decide +kernel
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl <;> first | exact cert_28533512397623549 | decide +kernel

private theorem cert_3195753388533837497 : Nat.Prime 3195753388533837497 := by
  apply lucas [2, 2, 2, 399469173566729687] (by decide) _ 3
  · rw [binary]; decide +kernel
  · simp_rw [binary]; decide +kernel
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> first | exact cert_399469173566729687 | decide +kernel

private theorem cert_31393 : Nat.Prime 31393 := by
  apply lucas [2, 2, 2, 2, 2, 3, 3, 109] (by decide) _ 5
  · rw [binary]; decide +kernel
  · simp_rw [binary]; decide +kernel
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | decide +kernel

private theorem cert_941791 : Nat.Prime 941791 := by
  apply lucas [2, 3, 5, 31393] (by decide) _ 6
  · rw [binary]; decide +kernel
  · simp_rw [binary]; decide +kernel
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> first | exact cert_31393 | decide +kernel

private theorem cert_1249496149681478115108100447481239 : Nat.Prime 1249496149681478115108100447481239 := by
  apply lucas [2, 3, 29, 941791, 2385931, 3195753388533837497] (by decide) _ 3
  · rw [binary]; decide +kernel
  · simp_rw [binary]; decide +kernel
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact cert_941791 | exact cert_2385931 | exact cert_3195753388533837497 | decide +kernel

private theorem cert_19927 : Nat.Prime 19927 := by
  apply lucas [2, 3, 3, 3, 3, 3, 41] (by decide) _ 6
  · rw [binary]; decide +kernel
  · simp_rw [binary]; decide +kernel
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | decide +kernel

private theorem cert_2041694201525630780780247644590609263347 : Nat.Prime 2041694201525630780780247644590609263347 := by
  apply lucas [2, 41, 19927, 1249496149681478115108100447481239] (by decide) _ 2
  · rw [binary]; decide +kernel
  · simp_rw [binary]; decide +kernel
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> first | exact cert_19927 | exact cert_1249496149681478115108100447481239 | decide +kernel

private theorem cert_494141 : Nat.Prime 494141 := by
  apply lucas [2, 2, 5, 31, 797] (by decide) _ 2
  · rw [binary]; decide +kernel
  · simp_rw [binary]; decide +kernel
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl <;> first | decide +kernel

private theorem cert_1979 : Nat.Prime 1979 := by
  apply lucas [2, 23, 43] (by decide) _ 2
  · rw [binary]; decide +kernel
  · simp_rw [binary]; decide +kernel
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl <;> first | decide +kernel

private theorem cert_47497 : Nat.Prime 47497 := by
  apply lucas [2, 2, 2, 3, 1979] (by decide) _ 5
  · rw [binary]; decide +kernel
  · simp_rw [binary]; decide +kernel
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl <;> first | exact cert_1979 | decide +kernel

private theorem cert_189989 : Nat.Prime 189989 := by
  apply lucas [2, 2, 47497] (by decide) _ 2
  · rw [binary]; decide +kernel
  · simp_rw [binary]; decide +kernel
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl <;> first | exact cert_47497 | decide +kernel

private theorem cert_3529 : Nat.Prime 3529 := by
  apply lucas [2, 2, 2, 3, 3, 7, 7] (by decide) _ 17
  · rw [binary]; decide +kernel
  · simp_rw [binary]; decide +kernel
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | decide +kernel

private theorem cert_140401 : Nat.Prime 140401 := by
  apply lucas [2, 2, 2, 2, 3, 3, 3, 5, 5, 13] (by decide) _ 11
  · rw [binary]; decide +kernel
  · simp_rw [binary]; decide +kernel
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | decide +kernel

private theorem cert_67777073484178321 : Nat.Prime 67777073484178321 := by
  apply lucas [2, 2, 2, 2, 3, 3, 5, 3529, 189989, 140401] (by decide) _ 11
  · rw [binary]; decide +kernel
  · simp_rw [binary]; decide +kernel
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact cert_3529 | exact cert_140401 | exact cert_189989 | decide +kernel

private theorem cert_5471 : Nat.Prime 5471 := by
  apply lucas [2, 5, 547] (by decide) _ 7
  · rw [binary]; decide +kernel
  · simp_rw [binary]; decide +kernel
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl <;> first | decide +kernel

private theorem cert_8304979 : Nat.Prime 8304979 := by
  apply lucas [2, 3, 11, 23, 5471] (by decide) _ 2
  · rw [binary]; decide +kernel
  · simp_rw [binary]; decide +kernel
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl <;> first | exact cert_5471 | decide +kernel

private theorem cert_1020847100762815390390123822295304635713 : Nat.Prime 1020847100762815390390123822295304635713 := by
  apply lucas [2, 2, 2, 2, 2, 2, 3, 11, 37, 67, 701, 494141, 8304979, 67777073484178321] (by decide) _ 5
  · rw [binary]; decide +kernel
  · simp_rw [binary]; decide +kernel
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact cert_494141 | exact cert_8304979 | exact cert_67777073484178321 | decide +kernel

/-- A concrete witness for every requested exponent threshold through 128. -/
theorem finite_128 (K : ℕ) (hK : K ≤ 128) :
    ∃ k p q : ℕ, K ≤ k ∧ p.Prime ∧ q.Prime ∧
      2^(k+1) < p ∧ 2^(k+1) < q ∧ p≠q ∧
      2^(k+1)*p*q < (2^(k+1)-1)*(p+1)*(q+1) ∧
      (2^(k+1)-1)*(p+1)*(q+1) < 2^(k+1)*p*q+q ∧
      2^(k+1) ≤ ((2^(k+1)-1)*(p+1)*(q+1)-2^(k+1)*p*q)%p := by
  exact ⟨128,2041694201525630780780247644590609263347,1020847100762815390390123822295304635713,hK,cert_2041694201525630780780247644590609263347,cert_1020847100762815390390123822295304635713,by decide +kernel⟩

end FiniteWitness
end OMA.R_Erdos470_erdos_470_parts_ii_R2_H2_R2
