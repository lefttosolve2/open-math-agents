import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R3

/-! A finite search for the odd prime-power components at each odd valuation a.
The exponent is the only unbounded search parameter in either hypothesis.
If 3 is simple, both each remaining component and its successor are prime to 3.
These odd components lie in one residue class modulo 6, so their sixth powers
give a sharper telescoping upper bound on the first unchosen component.
The repeated-3 branch uses the analogous bound for squares. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R2.H1.R2.H4.R3.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R2.H1.R2.H4.R3.H3
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R3_H3_R1

open Finset
open scoped BigOperators

private theorem ratio_step (wide : Bool) (j x : ℕ) (h : j + (if wide then 3 else 1 : ℕ) ≤ x) :
    j*(x+1)^((if wide then 6 else 2 : ℕ)) ≤ (j+(if wide then 6 else 2 : ℕ))*x^((if wide then 6 else 2 : ℕ)) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  cases wide <;> simp only [ Bool.false_eq_true, ↓reduceIte] <;> ring_nf <;> omega

/-- For distinct odd components above j, consecutive extremal values differ by two.
Squaring the abundancy ratios makes the bound telescope with this spacing. -/
theorem telescope (wide : Bool) (s : Finset ℕ) (sep : ∀ x ∈ s, ∀ y ∈ s, x < y → x+(if wide then 6 else 2 : ℕ) ≤ y) (j : ℕ)
    (hj : ∀ x ∈ s, j+(if wide then 3 else 1 : ℕ) ≤ x) :
    j * (∏ x ∈ s, (x+1))^((if wide then 6 else 2 : ℕ)) ≤ (j+(if wide then 6 else 2 : ℕ)*s.card) * (∏ x ∈ s, x)^((if wide then 6 else 2 : ℕ)) := by
  classical
  induction s using Finset.strongInduction generalizing j with
  | H s ih =>
    by_cases he : s.Nonempty
    · let x := s.min' he
      have hx : x ∈ s := s.min'_mem he
      have h0 := hj x hx
      have ht (y : ℕ) (hy : y ∈ s.erase x) : j+(if wide then 6 else 2 : ℕ)+(if wide then 3 else 1 : ℕ) ≤ y := by
        obtain ⟨hne, hym⟩ := Finset.mem_erase.mp hy
        have hh := sep x hx y hym (lt_of_le_of_ne (s.min'_le y hym) hne.symm)
        omega
      have hi := ih (s.erase x) (Finset.erase_ssubset hx)
        (fun u hu v hv => sep u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)) (j+(if wide then 6 else 2 : ℕ)) ht
      have one := ratio_step wide j x h0
      have card := Finset.card_erase_add_one hx
      rw [← Finset.mul_prod_erase s (fun y => y+1) hx,
          ← Finset.mul_prod_erase s (fun y => y) hx, mul_pow, mul_pow]
      calc
        _ = (j*(x+1)^((if wide then 6 else 2 : ℕ))) * (∏ y ∈ s.erase x, (y+1))^((if wide then 6 else 2 : ℕ)) := by ring
        _ ≤ ((j+(if wide then 6 else 2 : ℕ))*x^((if wide then 6 else 2 : ℕ))) * (∏ y ∈ s.erase x, (y+1))^((if wide then 6 else 2 : ℕ)) := Nat.mul_le_mul_right _ one
        _ = x^((if wide then 6 else 2 : ℕ)) * ((j+(if wide then 6 else 2 : ℕ)) * (∏ y ∈ s.erase x, (y+1))^((if wide then 6 else 2 : ℕ))) := by ring
        _ ≤ x^((if wide then 6 else 2 : ℕ)) * ((j+(if wide then 6 else 2 : ℕ)+(if wide then 6 else 2 : ℕ)*(s.erase x).card) * (∏ y ∈ s.erase x, y)^((if wide then 6 else 2 : ℕ))) :=
          Nat.mul_le_mul_left _ hi
        _ = _ := by rw [← card]; ring
    · simp [Finset.not_nonempty_iff_eq_empty.mp he]

private theorem window (wide : Bool) {s : Finset ℕ} (he : s.Nonempty) (ho : ∀ x ∈ s, Odd x)
    (sep : ∀ x ∈ s, ∀ y ∈ s, x < y → x+(if wide then 6 else 2 : ℕ) ≤ y) (size : ∀ x ∈ s, (if wide then 3 else 1 : ℕ) ≤ x)
    {P Q : ℕ} (hP : 0 < P) (hs : P*(∏ x ∈ s, (x+1)) = Q*(∏ x ∈ s, x)) :
    P < Q ∧ s.min' he ≤ (if wide then 3 else 1 : ℕ) + (if wide then 6 else 2 : ℕ)*s.card*P^((if wide then 6 else 2 : ℕ))/(Q^((if wide then 6 else 2 : ℕ))-P^((if wide then 6 else 2 : ℕ))) := by
  let x := s.min' he
  have pos (y : ℕ) (hy : y ∈ s) : 0 < y := (ho y hy).pos
  have Vpos := Finset.prod_pos pos
  have lt := Finset.prod_lt_prod_of_nonempty (g := fun y : ℕ => y+1) pos (fun _ _ => by omega) he
  have hPQ : P < Q := by
    by_contra! hn
    have h := Nat.mul_le_mul_right (∏ y ∈ s, y) hn
    have h' := Nat.mul_lt_mul_of_pos_left lt hP
    omega
  refine ⟨hPQ, ?_⟩
  let j := x-(if wide then 3 else 1 : ℕ)
  have hx0 := pos x (s.min'_mem he)
  have hxsize := size x (s.min'_mem he)
  have jx : j+(if wide then 3 else 1 : ℕ)=x := by dsimp [j]; omega
  have ht := telescope wide s sep j (fun y hy => jx ▸ s.min'_le y hy)
  have step : j*Q^((if wide then 6 else 2 : ℕ)) ≤ (j+(if wide then 6 else 2 : ℕ)*s.card)*P^((if wide then 6 else 2 : ℕ)) := by
    apply Nat.le_of_mul_le_mul_right (c := (∏ y ∈ s, y)^((if wide then 6 else 2 : ℕ))) _ (by positivity)
    calc
      _ = j*(Q*(∏ y ∈ s, y))^((if wide then 6 else 2 : ℕ)) := by ring
      _ = P^((if wide then 6 else 2 : ℕ)) * (j*(∏ y ∈ s, (y+1))^((if wide then 6 else 2 : ℕ))) := by rw [← hs]; ring
      _ ≤ P^((if wide then 6 else 2 : ℕ)) * ((j+(if wide then 6 else 2 : ℕ)*s.card)*(∏ y ∈ s, y)^((if wide then 6 else 2 : ℕ))) := Nat.mul_le_mul_left _ ht
      _ = _ := by ring
  have sq : P^((if wide then 6 else 2 : ℕ)) < Q^((if wide then 6 else 2 : ℕ)) := by exact Nat.pow_lt_pow_left hPQ (by cases wide <;> decide)
  have diff := Nat.sub_add_cancel (show P^((if wide then 6 else 2 : ℕ)) ≤ Q^((if wide then 6 else 2 : ℕ)) by omega)
  have bound : j ≤ (if wide then 6 else 2 : ℕ)*s.card*P^((if wide then 6 else 2 : ℕ))/(Q^((if wide then 6 else 2 : ℕ))-P^((if wide then 6 else 2 : ℕ))) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    nlinarith [congrArg (j * ·) diff]
  change x ≤ _
  omega

private theorem covers (wide : Bool) (allow : ℕ → Bool) (k : ℕ) (s : Finset ℕ) (P Q lo b : ℕ)
    (hlen : s.card ≤ k) (hP : 0 < P)
    (hdata : ∀ x ∈ s, Odd x ∧ IsPrimePow x ∧ lo ≤ x ∧ allow x = true)
    (hsize : ∀ x ∈ s, (if wide then 3 else 1 : ℕ) ≤ x)
    (sep : ∀ x ∈ s, ∀ y ∈ s, x < y → x+(if wide then 6 else 2 : ℕ) ≤ y)
    (hcop : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → x.Coprime y)
    (budget : (∑ x ∈ s, (x+1).factorization 2) = b)
    (bal : P*(∏ x ∈ s, (x+1)) = Q*(∏ x ∈ s, x)) :
    let search := fun (wide : Bool) (allow : ℕ → Bool) =>
    let d : ℕ := if wide then 6 else 2
    let h : ℕ := if wide then 3 else 1
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Finset ℕ)
      (fun b _ P Q => if b = 0 ∧ P = Q then {1} else ∅)
      (fun k prev b lo P Q =>
        if P = Q then (if b = 0 then {1} else ∅)
        else if Q < P then ∅ else
          let top := h + d * min b (k+1) * P^d / (Q^d-P^d)
          ((Finset.Icc lo top).filter (fun x => allow x ∧ x%2 = 1 ∧ IsPrimePow x ∧
            (x+1).factorization 2 ≤ b ∧ P*(x+1) ≤ Q*x)).biUnion fun x =>
              ((prev (b-(x+1).factorization 2) (x+d) (P*(x+1)) (Q*x)).filter
                (fun m => x.Coprime m)).image (x * ·))
    (∏ x ∈ s, x) ∈ search wide allow k b lo P Q := by
  intro search
  classical
  induction k generalizing s P Q lo b with
  | zero =>
    have hempty : s = ∅ := Finset.card_eq_zero.mp (by omega)
    subst s
    simp only [Finset.sum_empty] at budget
    simp only [Finset.prod_empty, mul_one] at bal
    subst b
    subst Q
    simp only [Finset.prod_empty]
    dsimp only [search]
    simp
  | succ k ih =>
    by_cases he : s.Nonempty
    · let x := s.min' he
      have hx : x ∈ s := s.min'_mem he
      have hxdata := hdata x hx
      have ⟨lt,top⟩ := window wide he (fun y hy => (hdata y hy).1) sep hsize hP bal
      have cpos (y : ℕ) (hy : y ∈ s) : 1 ≤ (y+1).factorization 2 :=
        Nat.prime_two.factorization_pos_of_dvd (by omega)
          (even_iff_two_dvd.mp <| (hdata y hy).1.add_one)
      have cb : s.card ≤ b := by
        rw [← budget]
        simpa using Finset.sum_le_sum cpos
      have upper : x ≤ (if wide then 3 else 1 : ℕ)+(if wide then 6 else 2 : ℕ)*min b (k+1)*P^((if wide then 6 else 2 : ℕ))/(Q^((if wide then 6 else 2 : ℕ))-P^((if wide then 6 else 2 : ℕ))) :=
        top.trans (Nat.add_le_add_left (Nat.div_le_div_right
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_min cb hlen)))) _)
      have card := Finset.card_erase_add_one hx
      have tailcost := Finset.add_sum_erase s (fun y : ℕ => (y+1).factorization 2) hx
      have next : (P*(x+1))*(∏ y ∈ s.erase x, (y+1)) =
          (Q*x)*(∏ y ∈ s.erase x, y) := by
        rw [mul_assoc, mul_assoc, Finset.mul_prod_erase s (fun y => y+1) hx, Finset.mul_prod_erase s (fun y => y) hx]
        exact bal
      have vpos : 0 < ∏ y ∈ s.erase x, y :=
        Finset.prod_pos (fun y hy => (hdata y (Finset.mem_of_mem_erase hy)).1.pos)
      have good : P*(x+1) ≤ Q*x := by
        apply Nat.le_of_mul_le_mul_right (c := ∏ y ∈ s.erase x, y) _ vpos
        exact (Nat.mul_le_mul_left _ (Finset.prod_le_prod' (fun y (_ : y ∈ s.erase x) => Nat.le_succ y))).trans (le_of_eq next)
      have rest := ih (s.erase x) (P*(x+1)) (Q*x) (x+(if wide then 6 else 2 : ℕ)) (b-(x+1).factorization 2)
        (by omega) (by positivity) (fun y hy => by
          obtain ⟨hne, hym⟩ := Finset.mem_erase.mp hy
          obtain ⟨oy,py,_,ay⟩ := hdata y hym
          refine ⟨oy,py,?_,ay⟩
          have hxy : x ≤ y := s.min'_le y hym
          exact sep x hx y hym (lt_of_le_of_ne hxy hne.symm))
        (fun y hy => hsize y (Finset.mem_of_mem_erase hy))
        (fun u hu v hv => sep u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv))
        (fun u hu v hv => hcop u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv))
        (by omega) next
      dsimp only [search]
      rw [if_neg lt.ne, if_neg (not_lt_of_ge lt.le)]
      apply Finset.mem_biUnion.mpr
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hxdata.2.2.1,upper⟩,
        hxdata.2.2.2, Nat.odd_iff.mp hxdata.1, hxdata.2.1, by omega, good⟩, ?_⟩
      exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨rest,
        Nat.coprime_prod_right_iff.mpr (fun y hy => hcop x hx y (Finset.mem_of_mem_erase hy)
          (Finset.mem_erase.mp hy).1.symm)⟩, Finset.mul_prod_erase s (fun y => y) hx⟩
    · have hempty := Finset.not_nonempty_iff_eq_empty.mp he
      subst s
      simp only [Finset.sum_empty] at budget
      simp only [Finset.prod_empty, mul_one] at bal
      subst b
      subst Q
      simp only [Finset.prod_empty]
      dsimp only [search]
      simp
private theorem components {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : Odd (padicValNat 2 n))
    (hc : padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1+p^n.factorization p).factorization 2) :
    let a := padicValNat 2 n
    ∃ s : Finset ℕ, (∀ x ∈ s, Odd x ∧ IsPrimePow x ∧ 3 ≤ x) ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → x.Coprime y) ∧
      (∑ x ∈ s, (x+1).factorization 2) = a+1 ∧
      n = 2^a*(∏ x ∈ s, x) ∧
      (2^a+1)*(∏ x ∈ s, (x+1)) = 2^(a+1)*(∏ x ∈ s, x) := by
  classical
  let w := fun p : ℕ => p^n.factorization p
  let t := n.primeFactors.erase 2
  have hn0 := hn.2.ne'
  have two : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    Nat.dvd_of_factorization_pos (by rw [Nat.factorization_def _ Nat.prime_two]; exact ha.pos.ne'),hn0⟩
  have dinfo (p : ℕ) (hp : p ∈ t) : p.Prime ∧ 0 < n.factorization p ∧ Odd p := by
    obtain ⟨hne,hs⟩ := Finset.mem_erase.mp hp
    obtain ⟨pp,hd,_⟩ := Nat.mem_primeFactors.mp hs
    exact ⟨pp,pp.factorization_pos_of_dvd hn0 hd,pp.odd_of_ne_two hne⟩
  have inj : Set.InjOn w (↑t) := by
    intro p hp q hq h
    have pd : p ∣ w q := h ▸ dvd_pow_self _ (dinfo p hp).2.1.ne'
    exact ((Nat.prime_dvd_prime_iff_eq (dinfo p hp).1 (dinfo q hq).1).mp
      ((dinfo p hp).1.dvd_of_dvd_pow pd))
  refine ⟨t.image w, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨pp,ep,op⟩ := dinfo p hp
    have gt : 1 < w p := one_lt_pow₀ pp.one_lt ep.ne'
    have oddw : Odd (w p) := op.pow
    exact ⟨oddw,(isPrimePow_nat_iff _).mpr ⟨p,_,pp,ep,rfl⟩,by
      obtain ⟨i,hi⟩ := oddw
      omega⟩
  · intro x hx y hy hne
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
    exact Nat.coprime_pow_primes _ _ (dinfo p hp).1 (dinfo q hq).1 (fun h => hne (congrArg w h))
  · rw [Finset.sum_image inj]
    simpa [w,t,add_comm] using hc.symm
  · rw [Finset.prod_image inj]
    have h := Finset.mul_prod_erase n.primeFactors w two
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn0] at h
    simpa [w,t,Nat.factorization_def _ Nat.prime_two] using h.symm
  · rw [Finset.prod_image inj, Finset.prod_image inj]
    have h := Finset.mul_prod_erase n.primeFactors (fun p => 1+w p) two
    have h' := Finset.mul_prod_erase n.primeFactors w two
    change _ = ∏ p ∈ n.primeFactors, (1+p^n.factorization p) at h
    change _ = ∏ p ∈ n.primeFactors, p^n.factorization p at h'
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at h
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn0] at h'
    have h := h.trans (congrArg (2 * ·) h'.symm)
    rw [pow_succ]
    simpa [w,t,Nat.factorization_def _ Nat.prime_two,add_comm,
      mul_assoc,mul_left_comm,mul_comm] using h

/-- With only a single factor of three in the odd part, every other odd component
is 1 modulo 6. The seed has already supplied the single three on the numerator side. -/
private theorem simple_residue (a : ℕ) (ha : Odd a) (s : Finset ℕ) (h3 : 3 ∈ s)
    (ho : ∀ x ∈ s, Odd x) (hc : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → x.Coprime y)
    (bal : (2^a+1)*(∏ x ∈ s, (x+1)) = 2^(a+1)*(∏ x ∈ s, x)) :
    ¬ 9 ∣ (2:ℕ)^a+1 ∧ ∀ x ∈ s.erase 3, x % 6 = 1 := by
  let t := s.erase 3
  have p3 : Nat.Prime 3 := by decide
  have ct : Nat.Coprime 3 (∏ y ∈ t, y) := Nat.coprime_prod_right_iff.mpr
    (fun y hy => hc 3 h3 y (Finset.mem_of_mem_erase hy) (Finset.mem_erase.mp hy).1.symm)
  have seed : 3 ∣ (2:ℕ)^a+1 := by simpa using ha.nat_add_dvd_pow_add_pow (2:ℕ) 1
  obtain ⟨z,hz⟩ := seed
  rw [← Finset.mul_prod_erase s (fun x => x+1) h3,
      ← Finset.mul_prod_erase s (fun x => x) h3, hz] at bal
  have eqn : z*(4*(∏ y ∈ t, (y+1))) = 2^(a+1)*(∏ y ∈ t, y) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    simpa [t,mul_assoc,mul_comm,mul_left_comm] using bal
  have nd : ¬ 3 ∣ z*(4*(∏ y ∈ t, (y+1))) := by
    rw [eqn]
    exact p3.coprime_iff_not_dvd.mp (((by decide : Nat.Coprime 3 2).pow_right _).mul_right ct)
  constructor
  · rw [hz]
    intro hd
    have dz : 3 ∣ z := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) (by simpa using hd : 3*3 ∣ 3*z)
    exact nd (dvd_mul_of_dvd_left dz _)
  · intro x hx
    have nx := p3.coprime_iff_not_dvd.mp (hc 3 h3 x (Finset.mem_of_mem_erase hx) (Finset.mem_erase.mp hx).1.symm)
    have ns : ¬ 3 ∣ x+1 := fun h => nd (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (h.trans (Finset.dvd_prod_of_mem (fun y => y+1) hx)) _) _)
    have ox := Nat.odd_iff.mp (ho x (Finset.mem_of_mem_erase hx))
    have mod2 := Nat.mod_mod_of_dvd x (by decide : 2 ∣ 6)
    have mod3 := Nat.mod_mod_of_dvd x (by decide : 3 ∣ 6)
    have nxr : x%3 ≠ 0 := fun h => nx (Nat.dvd_of_mod_eq_zero h)
    have nsr : (x+1)%3 ≠ 0 := fun h => ns (Nat.dvd_of_mod_eq_zero h)
    rw [Nat.add_mod] at nsr
    have lim := Nat.mod_lt x (by decide : 0 < 6)
    interval_cases h : x%6 <;> simp_all <;> omega
private theorem card_le_cost (s : Finset ℕ) (ho : ∀ x ∈ s, Odd x) :
    s.card ≤ ∑ x ∈ s, (x+1).factorization 2 := by
  have h (y : ℕ) (hy : y ∈ s) : 1 ≤ (y+1).factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd (by omega) (even_iff_two_dvd.mp (ho y hy).add_one)
  simpa using Finset.sum_le_sum h

def H1 : Prop :=
  let search := fun (wide : Bool) (allow : ℕ → Bool) =>
    let d : ℕ := if wide then 6 else 2
    let h : ℕ := if wide then 3 else 1
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Finset ℕ)
      (fun b _ P Q => if b = 0 ∧ P = Q then {1} else ∅)
      (fun k prev b lo P Q =>
        if P = Q then (if b = 0 then {1} else ∅)
        else if Q < P then ∅ else
          let top := h + d * min b (k+1) * P^d / (Q^d-P^d)
          ((Finset.Icc lo top).filter (fun x => allow x ∧ x%2 = 1 ∧ IsPrimePow x ∧
            (x+1).factorization 2 ≤ b ∧ P*(x+1) ≤ Q*x)).biUnion fun x =>
              ((prev (b-(x+1).factorization 2) (x+d) (P*(x+1)) (Q*x)).filter
                (fun m => x.Coprime m)).image (x * ·))
  ∃ A : ℕ, ∀ a : ℕ, (Odd a ∧ ∀ q ∈ ((2:ℕ)^a+1).primeFactors, q%8 = 1 ∨ q%8 = 3) → ¬ 9 ∣ (2:ℕ)^a+1 →
    (∃ m ∈ search true (fun x => decide (x%6 = 1)) (a-1) (a-1) 7 (4*((2^a+1)/3)) (2^(a+1)), ¬ Squarefree (3*m)) → a ≤ A

def H2 : Prop :=
  let search := fun (wide : Bool) (allow : ℕ → Bool) =>
    let d : ℕ := if wide then 6 else 2
    let h : ℕ := if wide then 3 else 1
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Finset ℕ)
      (fun b _ P Q => if b = 0 ∧ P = Q then {1} else ∅)
      (fun k prev b lo P Q =>
        if P = Q then (if b = 0 then {1} else ∅)
        else if Q < P then ∅ else
          let top := h + d * min b (k+1) * P^d / (Q^d-P^d)
          ((Finset.Icc lo top).filter (fun x => allow x ∧ x%2 = 1 ∧ IsPrimePow x ∧
            (x+1).factorization 2 ≤ b ∧ P*(x+1) ≤ Q*x)).biUnion fun x =>
              ((prev (b-(x+1).factorization 2) (x+d) (P*(x+1)) (Q*x)).filter
                (fun m => x.Coprime m)).image (x * ·))
  ∃ A : ℕ, ∀ a : ℕ, (Odd a ∧ ∀ q ∈ ((2:ℕ)^a+1).primeFactors, q%8 = 1 ∨ q%8 = 3) →
    (∃ m ∈ search false (fun _ => true) (a+1) (a+1) 5 (2^a+1) (2^(a+1)), 9 ∣ m) → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R3.H3 := by
  classical
  let search := fun (wide : Bool) (allow : ℕ → Bool) =>
      let d : ℕ := if wide then 6 else 2
      let h : ℕ := if wide then 3 else 1
      Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Finset ℕ)
        (fun b _ P Q => if b = 0 ∧ P = Q then {1} else ∅)
        (fun k prev b lo P Q =>
          if P = Q then (if b = 0 then {1} else ∅)
          else if Q < P then ∅ else
            let top := h + d * min b (k+1) * P^d / (Q^d-P^d)
            ((Finset.Icc lo top).filter (fun x => allow x ∧ x%2 = 1 ∧ IsPrimePow x ∧
              (x+1).factorization 2 ≤ b ∧ P*(x+1) ≤ Q*x)).biUnion fun x =>
                ((prev (b-(x+1).factorization 2) (x+d) (P*(x+1)) (Q*x)).filter
                  (fun m => x.Coprime m)).image (x * ·))
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn nonsq oddA three hq
  dsimp only
  intro budget _ _ _ _ _ _
  let a := padicValNat 2 n
  have so : (Odd a ∧ ∀ q ∈ ((2:ℕ)^a+1).primeFactors, q%8 = 1 ∨ q%8 = 3) := ⟨oddA,fun q h => hq q (Nat.prime_of_mem_primeFactors h) (Nat.dvd_of_mem_primeFactors h)⟩
  obtain ⟨s,data,cop,bs,nprod,bal⟩ := components hn oddA budget
  change (∑ x ∈ s, (x+1).factorization 2) = a+1 at bs
  change n = 2^a*(∏ x ∈ s, x) at nprod
  change (2^a+1)*(∏ x ∈ s, (x+1)) = 2^(a+1)*(∏ x ∈ s, x) at bal
  have oddpart : n / 2^a = ∏ x ∈ s, x := by
    conv_lhs => rw [nprod]
    exact Nat.mul_div_cancel_left _ (by positivity)
  have p3 := Nat.prime_three
  have dm : 3 ∣ ∏ x ∈ s, x := by
    rw [nprod] at three
    exact ((by decide : Nat.Coprime 3 2).pow_right _).dvd_of_dvd_mul_left three
  by_cases h3 : 3 ∈ s
  · let t := s.erase 3
    obtain ⟨hnine,res⟩ := simple_residue a oddA s h3 (fun x hx => (data x hx).1) cop bal
    have v3 : (3+1 : ℕ).factorization 2 = 2 := by
      change ((2:ℕ)^2).factorization 2 = 2
      exact Nat.factorization_pow_self Nat.prime_two
    have rem := Finset.add_sum_erase s (fun x : ℕ => (x+1).factorization 2) h3
    rw [v3,bs] at rem
    have bt : (∑ x ∈ t, (x+1).factorization 2) = a-1 := by dsimp [t]; omega
    have ts (x : ℕ) (hx : x ∈ t) := data x (Finset.mem_of_mem_erase hx)
    have tm : 3*(∏ x ∈ t, x) = ∏ x ∈ s, x := Finset.mul_prod_erase s (fun y => y) h3
    have seed : 3 ∣ (2:ℕ)^a+1 := by simpa using oddA.nat_add_dvd_pow_add_pow (2:ℕ) 1
    obtain ⟨z,hz⟩ := seed
    have hb : (4*((2^a+1)/3))*(∏ x ∈ t, (x+1)) = 2^(a+1)*(∏ x ∈ t, x) := by
      rw [hz,Nat.mul_div_cancel_left _ (by decide)]
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
      rw [← tm, ← Finset.mul_prod_erase s (fun x => x+1) h3, hz] at bal
      simpa [t,mul_assoc,mul_comm,mul_left_comm] using bal
    have hpos : 0 < 4*((2^a+1)/3) := by
      have ha := oddA.pos
      have pow : 2 ≤ (2:ℕ)^a := Nat.le_self_pow (by omega) _
      omega
    have mt : (∏ x ∈ t, x) ∈ search true (fun x => decide (x%6 = 1)) (a-1) (a-1) 7 (4*((2^a+1)/3)) (2^(a+1)) := by
      apply covers true _ _ t _ _ _ _ ((card_le_cost t (fun y hy => (ts y hy).1)).trans bt.le) hpos
      · intro x hx
        have r := res x hx
        have dx := ts x hx
        exact ⟨dx.1,dx.2.1,by omega,by simpa using r⟩
      · exact fun x hx => (ts x hx).2.2
      · intro x hx y hy lt
        have h1 := res x hx
        have h2 := res y hy
        change x+6 ≤ y
        omega
      · exact fun x hx y hy => cop x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
      · exact bt
      · exact hb
    apply (hA a so hnine ⟨_,mt,?_⟩).trans (le_max_left _ _)
    rwa [tm, ← oddpart]
  · have ms : (∏ x ∈ s, x) ∈ search false (fun _ => true) (a+1) (a+1) 5 (2^a+1) (2^(a+1)) := by
      apply covers false _ _ s _ _ _ _ ((card_le_cost s (fun y hy => (data y hy).1)).trans bs.le) (by positivity)
      · intro x hx
        obtain ⟨o,p,size⟩ := data x hx
        have ne : x ≠ 3 := fun h => h3 (h ▸ hx)
        have := Nat.odd_iff.mp o
        exact ⟨o,p,by omega,rfl⟩
      · exact fun x hx => (show 1 ≤ x by have := (data x hx).2.2; omega)
      · intro x hx y hy lt
        have h1 := Nat.odd_iff.mp (data x hx).1
        have h2 := Nat.odd_iff.mp (data y hy).1
        change x+2 ≤ y
        omega
      · exact cop
      · exact bs
      · exact bal
    obtain ⟨x,hx,dx⟩ := (p3.prime.dvd_finsetProd_iff (fun y : ℕ => y)).mp dm
    obtain ⟨p,e,pp,ep,he⟩ := (isPrimePow_nat_iff x).mp (data x hx).2.1
    rw [← he] at dx
    have pe : 3 = p := (Nat.prime_dvd_prime_iff_eq p3 pp).mp (p3.dvd_of_dvd_pow dx)
    subst p
    have ee : 2 ≤ e := by
      by_contra! hh
      have : e = 1 := by omega
      exact h3 (by simpa [← he,this] using hx)
    have dn : 9 ∣ x := he ▸ (pow_dvd_pow (3:ℕ) ee)
    exact (hB a so ⟨_,ms,dn.trans (Finset.dvd_prod_of_mem (fun y => y) hx)⟩).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R3_H3_R1
