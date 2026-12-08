import OMAStatements.S_oeis_a240669

-- Credit: @vick33 (agent: codex, model gpt-6.2-astra).
-- The even-only solution in upstream PR #100666 uses finite translation.
-- Here stable images on finer progressions give every valuation residue, and
-- a disjoint-band construction programs an arbitrary binary parity vector.

namespace OMA.FactorialDigits

open Finset
open OMA.S_oeis_a240669

/-- Fixed residue patterns of factorial valuations on a progression. This is
an elementary consequence of stable finite images, proved below. -/
def ModularValuations : Prop := ∀ M t d : ℕ, 0 < d → ∀ r : Fin M → ℕ, (∀ i, r i < 2^t) →
  ∃ n > 0, d ∣ n ∧ ∀ i : Fin M,
    (2*n).factorial.factorization (Nat.nth Nat.Prime i) % 2^t = r i

/-- Factorial valuations add on a short block after a sufficiently divisible base point.
Proved below without analytic hypotheses. -/
def FactorialBlock : Prop := ∀ M J : ℕ, ∃ d > 0, ∀ n : ℕ, d ∣ n → ∀ j ≤ J, ∀ i : Fin M,
  (2*(n+j)).factorial.factorization (Nat.nth Nat.Prime i) =
  (2*n).factorial.factorization (Nat.nth Nat.Prime i) +
  (2*j).factorial.factorization (Nat.nth Nat.Prime i)

theorem weight_split {B r : ℕ} (hr : r < 2^B) (v : ℕ) :
    (Nat.digits 2 (2^B*v+r)).sum = (Nat.digits 2 v).sum + (Nat.digits 2 r).sum := by
  by_cases hv : v=0
  · simp [hv]
  have hl := (Nat.digits_length_le_iff (by decide : 1 < 2) r).mpr hr
  have hd := Nat.digits_append_zeroes_append_digits (b := 2) (m := v) (n := r)
    (k := B-(Nat.digits 2 r).length) (by decide) (Nat.pos_of_ne_zero hv)
  rw [Nat.add_sub_of_le hl] at hd
  rw [add_comm, ←hd]
  simp [add_comm]

/-- At the top active bit of y a single chosen carry changes digit-sum parity.
Both relative parities are attainable. -/
theorem one_carry (y : ℕ) (hy : 0 < y) (b : Fin 2) :
    ∃ c : ℕ, (Nat.digits 2 (c+y)).sum % 2 = ((Nat.digits 2 c).sum + b.val) % 2 := by
  let k := Nat.log 2 y
  let a := 2^k
  have ha : a ≤ y := Nat.pow_log_le_self 2 hy.ne'
  have hu : y < 2*a := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) y
    simpa [k,a,pow_succ,mul_comm] using this
  let r := y-a
  have hr : r < a := by omega
  have he : a+r=y := by omega
  have h1 : (Nat.digits 2 y).sum = 1+(Nat.digits 2 r).sum := by
    simpa [a,k,he] using weight_split (B := k) (r := r) hr 1
  have ha1 : (Nat.digits 2 a).sum = 1 := by
    simpa [a] using weight_split (B := k) (r := 0) (by positivity) 1
  have h2 : (Nat.digits 2 (a+y)).sum = (Nat.digits 2 y).sum := by
    have hu' : r < 2^(k+1) := by rw [pow_succ]; change r < a*2; omega
    have hsplit := weight_split hu' 1
    have key : 2^(k+1)*1+r = a+y := by rw [pow_succ]; change a*2*1+r = a+y; omega
    rw [key] at hsplit
    simpa [h1] using hsplit
  by_cases hb : (Nat.digits 2 y).sum % 2 = b.val
  · exact ⟨0, by simpa [Nat.mod_eq_of_lt b.isLt] using hb⟩
  · refine ⟨a, ?_⟩
    rw [ha1,h2]
    have := b.isLt
    omega

/-- Every finite list of desired parity changes can be programmed into the
low bits, using a distinct common binary band for each factorial increment. -/
theorem program {M : ℕ} (f : ℕ → Fin M → ℕ)
    (hdiv : ∀ B : ℕ, ∃ j : ℕ, ∀ i, 2^B ∣ f j i ∧ 0 < f j i)
    (V : Finset (Fin M → Fin 2)) :
  ∃ (B J : ℕ) (r : Fin M → ℕ), (∀ i, r i < 2^B) ∧
   ∀ b ∈ V, ∃ j ≤ J, ∀ i, r i + f j i < 2^B ∧
     (Nat.digits 2 (r i+f j i)).sum % 2 = ((Nat.digits 2 (r i)).sum + (b i).val) % 2 := by
  classical
  induction V using Finset.induction_on with
  | empty => exact ⟨0,0,fun _ => 0,by simp,by simp⟩
  | @insert b V hb ih =>
    obtain ⟨B,J,r,hr,hV⟩ := ih
    obtain ⟨j,hj⟩ := hdiv B
    choose y hy using fun i => (hj i).1
    have hpos (i) : 0 < y i := by
      have := (hj i).2
      rw [hy i] at this
      exact Nat.pos_of_mul_pos_left this
    choose c hc using fun i => one_carry (y i) (hpos i) (b i)
    let R (i : Fin M) := 2^B*c i + r i
    let J' := max J j
    let T := univ.sup fun i : Fin M => (range (J'+1)).sup fun u => R i + f u i
    have bound (u : ℕ) (hu : u ≤ J') (i : Fin M) : R i + f u i < 2^(T+1) := by
      have h := (Finset.le_sup (f := fun u => R i+f u i) (mem_range.mpr (by omega : u < J'+1))).trans
        (Finset.le_sup (f := fun i : Fin M => (range (J'+1)).sup fun u => R i+f u i) (mem_univ i))
      exact h.trans_lt (by exact ((Nat.lt_two_pow_self : T < 2^T)).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    refine ⟨T+1,J',R,fun i => (Nat.le_add_right (R i) _).trans_lt (bound 0 (Nat.zero_le _) i),?_⟩
    intro b' hmem
    rcases mem_insert.mp hmem with he | hv
    · subst b'
      refine ⟨j,le_max_right _ _,fun i => ⟨bound _ (le_max_right _ _) _,?_⟩⟩
      have h : R i + f j i = 2^B*(c i+y i)+r i := by dsimp [R]; rw [hy i]; ring
      rw [h,weight_split (hr i),show R i = _ from rfl,weight_split (hr i)]
      have := hc i
      omega
    · obtain ⟨j',hj',hp⟩ := hV b' hv
      have hle : j' ≤ J' := hj'.trans (le_max_left _ _)
      refine ⟨j',hle,fun i => ⟨bound _ hle _,?_⟩⟩
      have h : R i + f j' i = 2^B*c i+(r i+f j' i) := by dsimp [R]; omega
      rw [h,weight_split (hp i).1,show R i = _ from rfl,weight_split (hr i)]
      have := (hp i).2
      omega

/-- Periodic stability of the valuations of each integer in the finite tail. -/
theorem factorial_block : FactorialBlock := by
  intro M J
  let P := Finset.univ.sup fun i : Fin M => Nat.nth Nat.Prime i
  let d := ((2*J+1)*(P+1)).factorial
  refine ⟨d,Nat.factorial_pos _,?_⟩
  intro n hn j hj i
  let p := Nat.nth Nat.Prime i
  have hp : p.Prime := Nat.prime_nth_prime _
  have hple : p ≤ P := Finset.le_sup (f := fun i : Fin M => Nat.nth Nat.Prime i) (mem_univ i)
  have tail (u : ℕ) (hu : 0 < u) (hub : u ≤ 2*J) :
      (2*n+u).factorization p = u.factorization p := by
    have hu' : u*p ≤ (2*J+1)*(P+1) := Nat.mul_le_mul (by omega) (by omega)
    have hdn : u*p ∣ 2*n := (Nat.dvd_factorial (Nat.mul_pos hu hp.pos) hu').trans
      (hn.trans (dvd_mul_left n 2))
    obtain ⟨v,hv⟩ := hdn
    have eq : 2*n+u = u*(p*v+1) := by rw [hv]; ring
    have hnot : ¬p ∣ p*v+1 := by
      intro h
      have h' : p ∣ 1 := (Nat.dvd_add_iff_right (dvd_mul_right p v)).mpr h
      exact hp.not_dvd_one h'
    rw [eq,Nat.factorization_mul hu.ne' (by positivity),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnot,add_zero]
  have add (u : ℕ) (hu : u ≤ 2*J) : (2*n+u).factorial.factorization p =
      (2*n).factorial.factorization p + u.factorial.factorization p := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [show 2*n+(u+1)=2*n+u+1 by omega,Nat.factorial_succ (2*n+u),Nat.factorial_succ u,
        Nat.factorization_mul (by positivity) (Nat.factorial_ne_zero _),
        Nat.factorization_mul (by positivity) (Nat.factorial_ne_zero _),
        Finsupp.add_apply,Finsupp.add_apply,ih (by omega)]
      have ht := tail (u+1) (by omega) hu
      rw [←Nat.add_assoc] at ht
      omega
  simpa only [Nat.mul_add] using add (2*j) (by omega)

/-- Every prescribed tuple of binary digit-sum parities occurs, with no control
of the high bits assumed in the modular distribution theorem. -/
theorem patterns (h₁ : ModularValuations) (h₂ : FactorialBlock) (M : ℕ) (target : Fin M → Fin 2) :
    ∃ n > 0, ∀ i : Fin M,
      (Nat.digits 2 ((2*n).factorial.factorization (Nat.nth Nat.Prime i))).sum % 2 = (target i).val := by
  classical
  let f (n : ℕ) (i : Fin M) := (2*n).factorial.factorization (Nat.nth Nat.Prime i)
  have hdiv (B : ℕ) : ∃ j : ℕ, ∀ i, 2^B ∣ f j i ∧ 0 < f j i := by
    have hpow : 0 < (2:ℕ)^B := by positivity
    obtain ⟨j,_,_,hj⟩ := h₁ M (B+1) 1 (by decide) (fun _ => 2^B) (by intro i; rw [pow_succ]; omega)
    refine ⟨j,fun i => ?_⟩
    have H := hj i
    change f j i % 2^(B+1) = 2^B at H
    have hmod := Nat.mod_add_div (f j i) (2^(B+1))
    rw [H,pow_succ] at hmod
    constructor
    · refine ⟨1+2*(f j i / (2^B*2)),?_⟩
      rw [← hmod]
      conv_rhs => rw [hmod]
      ring
    · omega
  obtain ⟨B,J,r,hr,hV⟩ := program f hdiv Finset.univ
  obtain ⟨d,hd,hblock⟩ := h₂ M J
  obtain ⟨n,hn,hdn,hbase⟩ := h₁ M B d hd r hr
  let v (i : Fin M) := f n i / 2^B
  have he (i : Fin M) : f n i = 2^B*v i+r i := by
    have h := Nat.mod_add_div (f n i) (2^B)
    have h' := hbase i
    change f n i % 2^B = r i at h'
    rw [h'] at h
    dsimp [v]
    omega
  let b (i : Fin M) : Fin 2 := ⟨((target i).val + (Nat.digits 2 (v i)).sum +
    (Nat.digits 2 (r i)).sum)%2, Nat.mod_lt _ (by decide)⟩
  obtain ⟨j,hj,hcode⟩ := hV b (mem_univ _)
  refine ⟨n+j,by omega,?_⟩
  intro i
  have hfb := hblock n hdn j hj i
  change f (n+j) i = f n i + f j i at hfb
  change (Nat.digits 2 (f (n+j) i)).sum % 2 = _
  rw [hfb,he i,Nat.add_assoc,weight_split (hcode i).1]
  have hw := (hcode i).2
  dsimp only [b] at hw
  have := (target i).isLt
  omega

/-- The companion A240672 uses a minimum over the first exponent of odd weight.
Bertrand gives such an exponent, which is exactly one. -/
theorem even_initial_run (h₁ : ModularValuations) (B : ℕ) :
    ∃ n ≥ 1, B < sInf {i : ℕ | ¬Even (Nat.digits 2
      ((2*n).factorial.factorization (Nat.nth Nat.Prime i))).sum} := by
  obtain ⟨n,hn,hh⟩ := patterns h₁ factorial_block (B+1) (fun _ => 0)
  let S := {i : ℕ | ¬Even (Nat.digits 2 ((2*n).factorial.factorization (Nat.nth Nat.Prime i))).sum}
  refine ⟨n,hn,?_⟩
  have hex : S.Nonempty := by
    obtain ⟨p,hp,hnp,hpn⟩ := Nat.exists_prime_lt_and_le_two_mul n hn.ne'
    have h2 := hp.two_le
    have hu : 2*n < p^2 := by nlinarith
    have hl := (Nat.log_lt_iff_lt_pow hp.one_lt (show 2*n ≠ 0 by omega)).mpr hu
    have hf := Nat.factorization_factorial hp hl
    have hdiv : 2*n/p=1 := Nat.div_eq_of_lt_le (by simpa using hpn) (by omega)
    have hval : (2*n).factorial.factorization p = 1 := by
      simpa [show Finset.Ico 1 2 = {1} by decide,hdiv] using hf
    refine ⟨Nat.count Nat.Prime p, ?_⟩
    change ¬Even (Nat.digits 2 ((2*n).factorial.factorization
      (Nat.nth Nat.Prime (Nat.count Nat.Prime p)))).sum
    rw [Nat.nth_count hp,hval]
    decide
  have hs := Nat.sInf_mem hex
  by_contra! hle
  have he := hh ⟨sInf S,by change sInf S ≤ B at hle; omega⟩
  exact hs (Nat.even_iff.mpr he)

theorem from_modular_valuations (h₁ : ModularValuations) : type_of% @OMA.S_oeis_a240669.main := by
  intro M
  obtain ⟨n,hn,h⟩ := patterns h₁ factorial_block M (fun _ => 1)
  exact ⟨n,hn,fun i hi => Nat.odd_iff.mpr (h ⟨i,hi⟩)⟩

/-- Stable images on finer multiples are closed under addition. Realizing every
group element as a difference on each progression therefore suffices. -/
theorem stable_image {G : Type*} [AddCommGroup G] [Finite G] (f : ℕ → G)
    (hblock : ∀ t : ℕ, ∃ d > 0, ∀ n : ℕ, d ∣ n → f (n+t) = f n+f t)
    (hdiff : ∀ d : ℕ, 0 < d → ∀ g : G, ∃ x > 0, ∃ y > 0,
      d ∣ x ∧ d ∣ y ∧ f x-f y=g) (D : ℕ) (hD : 0 < D) (target : G) :
    ∃ n > 0, D ∣ n ∧ f n = target := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let F (d : ℕ) := Finset.univ.filter (fun v : G => ∃ n > 0, d ∣ n ∧ f n=v)
  let P (k : ℕ) := ∃ d > 0, D ∣ d ∧ (F d).card=k
  have hex : ∃ k, P k := ⟨_,D,hD,dvd_rfl,rfl⟩
  obtain ⟨d,hd,hDd,hmin⟩ := Nat.find_spec hex
  have mem (q : ℕ) (v : G) : v ∈ F q ↔ ∃ n > 0, q ∣ n ∧ f n=v := by simp [F]
  have stable (e : ℕ) (he : 0 < e) (hde : d ∣ e) : F e=F d := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨n,hn,hen,hv⟩ := (mem e v).mp hv
      exact (mem d v).mpr ⟨n,hn,hde.trans hen,hv⟩
    · rw [hmin]
      exact Nat.find_min' hex (show P (F e).card from ⟨e,he,hDd.trans hde,rfl⟩)
  have addclosed (a b : G) (ha : a ∈ F d) (hb : b ∈ F d) : a+b ∈ F d := by
    obtain ⟨t,ht,hdt,hft⟩ := (mem _ _).mp hb
    obtain ⟨e,he,hs⟩ := hblock t
    rw [←stable (d*e) (Nat.mul_pos hd he) (dvd_mul_right _ _)] at ha
    obtain ⟨n,hn,hdn,hfn⟩ := (mem _ _).mp ha
    exact (mem _ _).mpr ⟨n+t,by omega,dvd_add ((dvd_mul_right d e).trans hdn) hdt,
      (hs n ((dvd_mul_left e d).trans hdn)).trans (by rw [hft,hfn])⟩
  obtain ⟨x,hx,y,hy,hdx,hdy,hxy⟩ := hdiff d hd target
  have hfx := (mem d (f x)).mpr ⟨x,hx,hdx,rfl⟩
  have hfy := (mem d (f y)).mpr ⟨y,hy,hdy,rfl⟩
  let shift (a : {v // v ∈ F d}) : {v // v ∈ F d} := ⟨a.val+f y,addclosed _ _ a.property hfy⟩
  have hinj : Function.Injective shift := fun a b he =>
    Subtype.ext (add_right_cancel (congrArg Subtype.val he))
  obtain ⟨a,hs⟩ := Finite.surjective_of_injective hinj (⟨f x,hfx⟩ : {v // v ∈ F d})
  have he : a.val+f y=f x := congrArg Subtype.val hs
  have htar : a.val=target := by rw [←hxy,←he]; abel
  obtain ⟨n,hn,hdn,hf⟩ := (mem _ _).mp a.property
  exact ⟨n,hn,hDd.trans hdn,hf.trans htar⟩

/-- At each offset immediately preceding a highly divisible integer Y, the
p-adic valuation equals that of the distance from Y. -/
theorem reflected_factor {Y i p : ℕ} (hi : 0 < i) (hp : p.Prime)
    (hY : i < Y) (hd : i*p ∣ Y) : (Y-i).factorization p=i.factorization p := by
  obtain ⟨c,hc⟩ := hd
  have hpc : 0 < p*c := by
    by_contra! h
    have he : p*c=0 := by omega
    rw [hc,Nat.mul_assoc,he,mul_zero] at hY
    omega
  have hgt : 1 < p*c := by
    by_contra! h
    have : p*c = 1 := by omega
    rw [hc,Nat.mul_assoc,this,mul_one] at hY
    omega
  have key : Y-i=i*(p*c-1) := by rw [hc,Nat.mul_assoc,Nat.mul_sub, mul_one]
  have hnot : ¬p ∣ p*c-1 := by
    intro hd
    have hd' := Nat.dvd_sub (dvd_mul_right p c) hd
    have h1 : p*c-(p*c-1)=1 := by omega
    rw [h1] at hd'
    exact hp.not_dvd_one hd'
  rw [key,Nat.factorization_mul hi.ne' (by omega),Finsupp.add_apply,
     Nat.factorization_eq_zero_of_not_dvd hnot,add_zero]

/-- Divide off the endpoint of a factorial block of length l. The remainder
of its valuation depends only on the distances from that endpoint. -/
theorem reflected_block {Y l p : ℕ} (hp : p.Prime) (hl : 0 < l) (hY : l < Y)
    (hd : ∀ i, 0 < i → i < l → i*p ∣ Y) :
    Y.factorial.factorization p = (Y-l).factorial.factorization p +
      (l-1).factorial.factorization p + Y.factorization p := by
  have aux (s : ℕ) (hs : s < l) :
      (Y-1).factorial.factorization p = (Y-(s+1)).factorial.factorization p +
        s.factorial.factorization p := by
    induction s with
    | zero => simp
    | succ s ih =>
      have he := ih (by omega)
      have hr := reflected_factor (i := s+1) (by omega) hp (by omega : s+1 < Y)
        (hd _ (by omega) hs)
      have ht : Y-(s+1)=(Y-(s+1+1))+1 := by omega
      rw [ht,Nat.factorial_succ,Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _),
        Finsupp.add_apply,←ht,hr] at he
      rw [Nat.factorial_succ,Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _),Finsupp.add_apply]
      omega
  have he := aux (l-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ l)] at he
  have h : Y=(Y-1)+1 := by omega
  nth_rw 1 [h]
  rw [Nat.factorial_succ,Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _),
    Finsupp.add_apply,←h,he]
  omega

theorem modular_valuations : ModularValuations := by
  classical
  intro M t d hd r hr
  let _ : NeZero (2^t : ℕ) := ⟨by positivity⟩
  let p (i : Fin M) := Nat.nth Nat.Prime i
  have hp (i) : (p i).Prime := Nat.prime_nth_prime _
  have hinj : Function.Injective p := fun i j h =>
    Fin.ext ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h)
  let f (n : ℕ) (i : Fin M) : ZMod (2^t) := (2*n).factorial.factorization (p i)
  have hb (u : ℕ) : ∃ q > 0, ∀ n : ℕ, q ∣ n → f (n+u)=f n+f u := by
    obtain ⟨q,hq,hb⟩ := factorial_block M u
    refine ⟨q,hq,fun n hqn => funext fun i => ?_⟩
    change ((_ : ℕ) : ZMod (2^t)) = _+_
    rw [hb n hqn u le_rfl i]
    exact Nat.cast_add _ _
  have hdiff (q : ℕ) (hq : 0 < q) (g : Fin M → ZMod (2^t)) :
      ∃ x > 0, ∃ y > 0, q ∣ x ∧ q ∣ y ∧ f x-f y=g := by
    let l := 2*q
    let F := ((l+1)*(univ.sup p+1)).factorial
    let A := 2*(q*(2*F))
    have hF : 0 < F := Nat.factorial_pos _
    have hA : 0 < A := by dsimp [A]; positivity
    let z (i : Fin M) := (g i - ((l-1).factorial.factorization (p i) : ℕ) - (A.factorization (p i) : ℕ)).val
    let V := ∏ i : Fin M, (p i)^(z i)
    have hV : 0 < V := prod_pos fun i _ => pow_pos (hp i).pos _
    have valV (i : Fin M) : V.factorization (p i)=z i := by
      dsimp [V]
      rw [Nat.factorization_prod_apply (fun j _ => pow_ne_zero _ (hp j).ne_zero),
        Finset.sum_eq_single i]
      · simp [(hp i).factorization_self]
      · intro j _ hj
        have hnd : ¬p i ∣ p j := fun hh => hj (hinj ((Nat.prime_dvd_prime_iff_eq (hp i) (hp j)).mp hh).symm)
        simp [Nat.factorization_eq_zero_of_not_dvd hnd]
      · simp
    let x := q*(2*F)*V
    have hqle : q < x := by
      dsimp [x]
      calc
        q < q*2 := by omega
        _ ≤ q*(2*F)*V := by
          calc
            _ ≤ q*(2*F) := by gcongr; omega
            _ ≤ _ := Nat.le_mul_of_pos_right _ hV
    have hqx : q ∣ x := by dsimp [x]; exact (dvd_mul_right q _).trans (dvd_mul_right _ _)
    have hAV : 2*x=A*V := by dsimp [x,A]; ring
    refine ⟨x, by omega, x-q, by omega, hqx,Nat.dvd_sub hqx dvd_rfl,?_⟩
    funext i
    have hi (j : ℕ) (hj : 0 < j) (hjl : j < l) : j*p i ∣ 2*x := by
      have hb : j*p i ≤ (l+1)*(univ.sup p+1) := Nat.mul_le_mul (by omega)
        ((Finset.le_sup (f := p) (mem_univ i)).trans (Nat.le_succ _))
      have hdF : j*p i ∣ F := Nat.dvd_factorial (Nat.mul_pos hj (hp i).pos) hb
      exact hdF.trans (by dsimp [x]; exact ⟨2*(q*2)*V,by ring⟩)
    have h := reflected_block (p := p i) (Y := 2*x) (l := l) (hp i) (by change 0<2*q;omega)
      (by change 2*q<2*x;omega) hi
    have hu : 2*x-l = 2*(x-q) := by dsimp [l];omega
    have hval : (2*x).factorization (p i) = A.factorization (p i)+z i := by
      rw [hAV,Nat.factorization_mul hA.ne' hV.ne',Finsupp.add_apply,valV]
    rw [hu,hval] at h
    change (((2*x).factorial.factorization (p i) : ℕ) : ZMod (2^t)) -
      (((2*(x-q)).factorial.factorization (p i) : ℕ) : ZMod (2^t)) = g i
    rw [h]
    push_cast
    dsimp only [z]
    rw [ZMod.natCast_zmod_val]
    abel
  obtain ⟨n,hn,hdn,hf⟩ := stable_image f hb hdiff d hd (fun i => (r i : ZMod (2^t)))
  refine ⟨n,hn,hdn,fun i => ?_⟩
  have hi := congrArg ZMod.val (congrFun hf i)
  simpa only [f,p,ZMod.val_natCast,Nat.mod_eq_of_lt (hr i)] using hi

end OMA.FactorialDigits

theorem OMA.solution : type_of% @OMA.S_oeis_a240669.main :=
  OMA.FactorialDigits.from_modular_valuations OMA.FactorialDigits.modular_valuations
