import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Prime.Basic

/-!
An arbitrary-depth sieve for powers of two in base three. Each added ternary
digit rules out exactly one of the three lifts of every exponent class.
Background: J. C. Lagarias, "Ternary expansions of powers of 2" (2009),
https://arxiv.org/abs/math/0512006. The imported digit lemma is by @tugayabdulla.
-/
namespace OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R1_H1_R1


private theorem period_pos (i : ℕ) :
  let period (i : ℕ) := 2 * 3^i
  0 < period i := by
  intro period
  change 0 < 2 * 3^i; positivity
private theorem place_pos (i : ℕ) :
  let place (i : ℕ) := 3^(i+1)
  0 < place i := by
  intro place
  change 0 < 3^(i+1); positivity
private theorem place_gt_one (i : ℕ) :
  let place (i : ℕ) := 3^(i+1)
  1 < place i := by
  intro place
  change 1 < 3^(i+1)
  rw [pow_succ]
  have h : 0 < (3:ℕ)^i := by positivity
  omega

private theorem period_succ (i : ℕ) :
  let period (i : ℕ) := 2 * 3^i
  period (i+1) = period i * 3 := by
  intro period
  simp [period,pow_succ,Nat.mul_assoc]
private theorem place_succ (i : ℕ) :
  let place (i : ℕ) := 3^(i+1)
  place (i+1) = place i * 3 := by
  intro place
  change 3^(i+1+1) = 3^(i+1)*3
  rw [pow_succ 3 (i+1)]

/-- Multiplication by this power of two advances the next trit by a unit. -/
theorem lifted_period (i : ℕ) :
  let period (i : ℕ) := 2 * 3^i
  let place (i : ℕ) := 3^(i+1)
  ∃ k : ℕ, 2^(period i) = 1 + place i*(1+3*k) := by
  intro period place
  induction i with
  | zero => exact ⟨0,by decide⟩
  | succ i ih =>
    obtain ⟨k,hk⟩ := ih
    let z := 3^i
    let t := 1+3*k
    refine ⟨k + z*t^2 + z^2*t^3,?_⟩
    have ps : period (i+1)=period i*3 := period_succ i
    have ms : place (i+1)=place i*3 := place_succ i
    rw [ps,pow_mul,hk,ms]
    change (1 + (3^(i+1))*(1+3*k))^3 = 1 + (3^(i+1)*3)*(1+3*(k+z*t^2+z^2*t^3))
    rw [pow_succ]
    dsimp [z,t]
    ring

private theorem pow_residue (i n : ℕ) :
  let period (i : ℕ) := 2 * 3^i
  let place (i : ℕ) := 3^(i+1)
  2^n % place i = 2^(n%period i) % place i := by
  intro period place
  obtain ⟨k,hk⟩ := lifted_period i
  have hp : 2^period i % place i = 1 := by
    rw [hk,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (place_gt_one i)]
  conv_lhs => rw [← Nat.div_add_mod n (period i),pow_add,pow_mul]
  rw [Nat.mul_mod,Nat.pow_mod,hp,one_pow]
  simp

theorem trit_period (i n : ℕ) :
  let period (i : ℕ) := 2 * 3^i
  let place (i : ℕ) := 3^(i+1)
  let trit (i n : ℕ) := 2^n / place i % 3
  trit i n = trit i (n % period (i+1)) := by
  intro period place trit
  unfold trit
  have residue : 2^n % (place i*3) = 2^(n%period (i+1)) % (place i*3) := by
    rw [← place_succ]
    exact pow_residue (i+1) n
  simpa only [Nat.mod_mul_right_div_self] using congrArg (fun x => x/place i) residue

/-- The digit test can be evaluated with modular exponentiation. Only the
residue modulo three times the place value is needed. -/
theorem trit_modular (i n : ℕ) :
    (2^n % (3^(i+1)*3)) / 3^(i+1) = 2^n / 3^(i+1) % 3 :=
  Nat.mod_mul_right_div_self _ _ _

theorem trit_shift (i r : ℕ) :
  let period (i : ℕ) := 2 * 3^i
  let place (i : ℕ) := 3^(i+1)
  let trit (i n : ℕ) := 2^n / place i % 3
  trit i (r+period i) = (trit i r + 2^r%3)%3 := by
  intro period place trit
  obtain ⟨k,hk⟩ := lifted_period i
  have e : 2^(r+period i) = 2^r + place i*(2^r*(1+3*k)) := by
    rw [pow_add,hk]
    ring
  unfold trit
  rw [e,Nat.add_mul_div_left _ _ (place_pos i),Nat.add_mod]
  have hr : 2^r * (1+3*k) % 3 = 2^r % 3 := by
    rw [Nat.mul_mod,Nat.add_mul_mod_self_left]
    simp
  rw [hr]


theorem children_length (i r : ℕ) :
  let period (i : ℕ) := 2 * 3^i
  let place (i : ℕ) := 3^(i+1)
  let trit (i n : ℕ) := 2^n / place i % 3
  let children (i r : ℕ) := [r,r+period i,r+period i+period i].filter (fun n => trit i n != 2)
  (children i r).length = 2 := by
  intro period place trit children
  have unit : 2^r%3 = 1 ∨ 2^r%3 = 2 := by
    have nz : ¬ 3 ∣ (2:ℕ)^r := by
      intro h
      exact (by decide : ¬ 3 ∣ (2:ℕ)) (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h)
    have lt := Nat.mod_lt (2^r) (by decide : 0<3)
    have ne : 2^r%3 ≠ 0 := fun h => nz (Nat.dvd_of_mod_eq_zero h)
    omega
  obtain ⟨k,hk⟩ := lifted_period i
  change 2^(period i) = 1 + place i*(1+3*k) at hk
  have shiftUnit : 2^(r+period i)%3 = 2^r%3 := by
    have three : 3 ∣ place i := by exact ⟨3^i,by simp [place,pow_succ,Nat.mul_comm]⟩
    obtain ⟨u,hu⟩ := three
    rw [pow_add,hk,hu]
    have e : 2^r * (1 + 3*u*(1+3*k)) = 2^r + 3*(2^r*u*(1+3*k)) := by ring
    rw [e,Nat.add_mul_mod_self_left]
  have first : trit i (r+period i)=(trit i r + 2^r%3)%3 := trit_shift i r
  have second : trit i (r+period i+period i)=(trit i (r+period i) + 2^(r+period i)%3)%3 := trit_shift i (r+period i)
  rw [shiftUnit] at second
  have edge : trit i r=0 ∨ trit i r=1 ∨ trit i r=2 := by
    have h : trit i r<3 := Nat.mod_lt _ (by decide)
    omega
  rcases edge with h|h|h <;> rcases unit with u|u <;>
    simp [h,u] at first <;> simp [first,u] at second <;>
    simp [children,h,first,second]


private theorem flat_length (i : ℕ) (s : List ℕ) :
  let period (i : ℕ) := 2 * 3^i
  let place (i : ℕ) := 3^(i+1)
  let trit (i n : ℕ) := 2^n / place i % 3
  let children (i r : ℕ) := [r,r+period i,r+period i+period i].filter (fun n => trit i n != 2)
  (s.flatMap (children i)).length = s.length*2 := by
  intro period place trit children
  induction s with
  | nil => simp
  | cons a s ih =>
    have h : (children i a).length = 2 := children_length i a
    simp only [List.flatMap_cons,List.length_append,h,ih,List.length_cons]
    omega

theorem leaves_length (i d r : ℕ) :
  let period (i : ℕ) := 2 * 3^i
  let place (i : ℕ) := 3^(i+1)
  let trit (i n : ℕ) := 2^n / place i % 3
  let children (i r : ℕ) := [r,r+period i,r+period i+period i].filter (fun n => trit i n != 2)
  let leaves (i d r : ℕ) := Nat.rec (motive := fun _ => List ℕ) [r] (fun j acc => acc.flatMap (children (i+j))) d
  (leaves i d r).length = 2^d := by
  intro period place trit children leaves
  induction d with
  | zero => rfl
  | succ d ih =>
    change ((leaves i d r).flatMap (children (i+d))).length = 2^(d+1)
    have h : ((leaves i d r).flatMap (children (i+d))).length=(leaves i d r).length*2 := flat_length (i+d) _
    rw [h,ih,pow_succ]

private theorem step_mem (i n : ℕ) (miss : 2 ∉ Nat.digits 3 (2^n)) :
  let period (i : ℕ) := 2 * 3^i
  let place (i : ℕ) := 3^(i+1)
  let trit (i n : ℕ) := 2^n / place i % 3
  let children (i r : ℕ) := [r,r+period i,r+period i+period i].filter (fun n => trit i n != 2)
  n%period (i+1) ∈ children i (n%period i) := by
  intro period place trit children
  let p := period i
  let a := n%period (i+1)
  have hp : 0<p := period_pos i
  have ps : period (i+1)=p*3 := period_succ i
  have cap : a < p*3 := ps ▸ (show a < period (i+1) from Nat.mod_lt n (period_pos (i+1)))
  have rem : a%p = n%p := by
    apply Nat.mod_mod_of_dvd
    exact ⟨3,period_succ i⟩
  have decomp := Nat.mod_add_div a p
  rw [rem] at decomp
  have qlt : a/p<3 := (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [Nat.mul_comm] using cap)
  have cases (q : ℕ) (bound : q<3) : q=0 ∨ q=1 ∨ q=2 := by omega
  have branches : a ∈ [n%p,n%p+p,n%p+p+p] := by
    rcases cases (a/p) qlt with h|h|h
    all_goals rw [h] at decomp
    all_goals simp only [Nat.mul_zero,Nat.mul_one,Nat.mul_two,Nat.add_zero] at decomp
    all_goals simp only [List.mem_cons,List.not_mem_nil,or_false]
    all_goals omega
  apply List.mem_filter.mpr
  refine ⟨branches,bne_iff_ne.mpr ?_⟩
  intro h
  apply miss
  apply OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R1.two_digit (i+1) (2^n)
  exact (trit_period i n).trans h

theorem survivor_mem (i d n : ℕ) (miss : 2 ∉ Nat.digits 3 (2^n)) :
  let period (i : ℕ) := 2 * 3^i
  let place (i : ℕ) := 3^(i+1)
  let trit (i n : ℕ) := 2^n / place i % 3
  let children (i r : ℕ) := [r,r+period i,r+period i+period i].filter (fun n => trit i n != 2)
  let leaves (i d r : ℕ) := Nat.rec (motive := fun _ => List ℕ) [r] (fun j acc => acc.flatMap (children (i+j))) d
  n%period (i+d) ∈ leaves i d (n%period i) := by
  intro period place trit children leaves
  induction d with
  | zero => exact List.mem_cons_self
  | succ d ih =>
    exact List.mem_flatMap.mpr ⟨n%period (i+d),ih,step_mem (i+d) n miss⟩

/-- Only two lifts per surviving class are left after each additional digit. -/
def H1 : Prop :=
  let period (i : ℕ) := 2 * 3^i
  let place (i : ℕ) := 3^(i+1)
  let trit (i n : ℕ) := 2^n / place i % 3
  let children (i r : ℕ) := [r,r+period i,r+period i+period i].filter (fun n => trit i n != 2)
  let leaves (i d r : ℕ) := Nat.rec (motive := fun _ => List ℕ) [r] (fun j acc => acc.flatMap (children (i+j))) d
  ∀ i d n : ℕ, (leaves i d (n%period i)).length = 2^d ∧
  (2 ∉ Nat.digits 3 (2^n) → n%period (i+d) ∈ leaves i d (n%period i))

theorem H1_holds : H1 := by
  dsimp only [H1]
  intro i d n
  exact ⟨leaves_length i d _,survivor_mem i d n⟩

/-- At twelve further digits the open step concerns 4096 candidate lifts per
initial class, among 531441 possible lifts. -/
def H2 : Prop :=
  let period (i : ℕ) := 2 * 3^i
  let place (i : ℕ) := 3^(i+1)
  let trit (i n : ℕ) := 2^n / place i % 3
  let children (i r : ℕ) := [r,r+period i,r+period i+period i].filter (fun n => trit i n != 2)
  let leaves (i d r : ℕ) := Nat.rec (motive := fun _ => List ℕ) [r] (fun j acc => acc.flatMap (children (i+j))) d
  ∀ n : ℕ, 8<n → n%118098 ∈ ([2,39368,8,39374,39390,78756,39392,78758,72,78804,39492,78858,186,78918,39606,78972,39608,78974,332,39698,474,79206,560,79292,728,79460,774,79506,40238,79604,992,79724,40394,79760,1044,79776,1046,79778,40556,79922,1260,79992,40826,80192,1478,40844,40848,80214,1644,80376,41012,80378,1676,41042,41064,80430,41066,80432,1844,80576,1878,41244,41298,80664,41312,80678,41372,80738,41496,80862,2184,80916,2186,80918,41568,80934,2330,81062,2450,81182,2454,81186,2456,81188,2486,81218,2580,81312,42270,81636,2936,42302,3248,42614,3314,42680,3336,82068,3464,82196,3482,82214,42932,82298,43112,82478,3800,43166,43404,82770,4076,82808,4106] : List ℕ) →
  n%period 22 ∈ leaves 10 12 (n%118098) → 2 ∈ Nat.digits 3 (2^n)

theorem main : H1 → H2 → OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro counts rest n hn hr
  by_contra miss
  exact miss (rest n hn hr ((counts 10 12 n).2 miss))

end OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R1_H1_R1
