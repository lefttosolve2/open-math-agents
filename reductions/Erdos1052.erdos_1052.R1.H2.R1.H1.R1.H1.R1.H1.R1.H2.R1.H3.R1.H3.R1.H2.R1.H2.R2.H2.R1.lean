import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R2_H2_R1

open Finset

private noncomputable def closure (A : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (A+1)).filter fun q =>
    ∃ r : ℕ, r.Prime ∧ 3 < r ∧ r ∣ A ∧
      Relation.ReflTransGen
        (fun a b : ℕ => b.Prime ∧ 3 < b ∧ b ∣ a+1) r q

private theorem prime_mem_of_dvd_prod {P : Finset ℕ}
    (pr : ∀ q ∈ P, q.Prime) {r : ℕ} (hr : r.Prime)
    (hd : r ∣ ∏ q ∈ P, q) : r ∈ P := by
  obtain ⟨q,hq,dq⟩ := hr.prime.exists_mem_finset_dvd hd
  have eq := (Nat.prime_dvd_prime_iff_eq hr (pr q hq)).mp dq
  rwa [eq]

private theorem closure_eq {A D : ℕ} {P : Finset ℕ}
    (hA : 0 < A) (pr : ∀ q ∈ P, q.Prime ∧ 3 < q)
    (clean : ∀ q : ℕ, q.Prime → 3 < q → ¬ q ∣ D)
    (bal : A*(∏ q ∈ P, (q+1)) = D*(∏ q ∈ P, q)) :
    closure A = P := by
  classical
  have from_left {q : ℕ} (hq : q.Prime) (q3 : 3 < q)
      (hd : q ∣ A*(∏ a ∈ P, (a+1))) : q ∈ P := by
    rw [bal] at hd
    exact prime_mem_of_dvd_prod (fun a ha => (pr a ha).1) hq
      ((hq.dvd_mul.mp hd).resolve_left (clean q hq q3))
  have reach {r q : ℕ} (hr : r ∈ P)
      (path : Relation.ReflTransGen
        (fun a b : ℕ => b.Prime ∧ 3 < b ∧ b ∣ a+1) r q) : q ∈ P := by
    induction path with
    | refl => exact hr
    | tail _ edge ih =>
        exact from_left edge.1 edge.2.1 (dvd_mul_of_dvd_right
          (edge.2.2.trans (Finset.dvd_prod_of_mem (fun a : ℕ => a+1) ih)) A)
  ext q
  constructor
  · intro hq
    unfold closure at hq
    obtain ⟨_,r,rp,r3,rd,path⟩ := Finset.mem_filter.mp hq
    exact reach (from_left rp r3 (dvd_mul_of_dvd_left rd _)) path
  · intro hq
    by_contra hbad
    let S := P \ closure A
    have hn : S.Nonempty := ⟨q,Finset.mem_sdiff.mpr ⟨hq,hbad⟩⟩
    let b := S.max' hn
    have hb : b ∈ S := S.max'_mem hn
    obtain ⟨bP,bC⟩ := Finset.mem_sdiff.mp hb
    obtain ⟨bp,b3⟩ := pr b bP
    have bd : b ∣ A*(∏ a ∈ P, (a+1)) := by
      rw [bal]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun a : ℕ => a) bP) D
    rcases bp.dvd_mul.mp bd with seed | step
    · apply bC
      unfold closure
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hA seed)),
          b,bp,b3,seed,Relation.ReflTransGen.refl⟩
    · obtain ⟨a,aP,ab⟩ := bp.prime.exists_mem_finset_dvd step
      obtain ⟨ap,a3⟩ := pr a aP
      have low :=
        OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le
          bp (by omega) ap (by omega) ab
      have lt : b < a := by omega
      have aC : a ∈ closure A := by
        by_contra ha
        have aS : a ∈ S := Finset.mem_sdiff.mpr ⟨aP,ha⟩
        exact (not_le_of_gt lt) (S.le_max' a aS)
      apply bC
      unfold closure at aC ⊢
      obtain ⟨aRange,r,rp,r3,rd,path⟩ := Finset.mem_filter.mp aC
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (lt.trans (Finset.mem_range.mp aRange)),
          r,rp,r3,rd,path.tail ⟨bp,b3,ab⟩⟩

private theorem prime_not_dvd_pow {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) {j : ℕ} : ¬ p ∣ q^j := by
  intro hd
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd))

private theorem strip_power {p a b j : ℕ} (hp : p.Prime)
    (hb : ¬ p ∣ b) (hd : p^j ∣ a*b) : p^j ∣ a := by
  induction j generalizing a with
  | zero => simp
  | succ j ih =>
      have first : p ∣ a*b := (dvd_pow_self p (Nat.succ_ne_zero j)).trans hd
      obtain ⟨c,hc⟩ := (hp.dvd_mul.mp first).resolve_right hb
      obtain ⟨d,hd⟩ := hd
      have divided : c*b = p^j*d := by
        apply Nat.eq_of_mul_eq_mul_left hp.pos
        calc
          p*(c*b) = a*b := by rw [hc]; ring
          _ = p^(j+1)*d := hd
          _ = p*(p^j*d) := by rw [pow_succ]; ring
      obtain ⟨e,he⟩ := ih (a := c) ⟨d,divided⟩
      exact ⟨e,by rw [hc,he,pow_succ]; ring⟩

private theorem exact_power_left {p a b d j : ℕ} (hp : p.Prime)
    (hb : ¬ p ∣ b) (hd : ¬ p ∣ d) (eq : a*b = p^j*d) :
    p^j ∣ a ∧ ¬ p^(j+1) ∣ a := by
  constructor
  · apply strip_power hp hb
    rw [eq]
    exact dvd_mul_right _ _
  · intro excess
    have hit : p^(j+1) ∣ p^j*d := by
      rw [←eq]
      exact dvd_mul_of_dvd_left excess b
    have le := Nat.le_of_dvd (Nat.pow_pos hp.pos) (strip_power hp hd hit)
    have lt : p^j < p^(j+1) := by
      rw [pow_succ]
      simpa only [mul_one] using
        (Nat.mul_lt_mul_of_pos_left hp.one_lt (Nat.pow_pos (n := j) hp.pos))
    exact (not_le_of_gt lt) le

private theorem source_mod_nine {t : ℕ} (ht : Odd t) :
    (2^(mersenne t)+1) % 9 = 3 := by
  have t3 : (2^t : ℕ) % 3 = 2 := by
    obtain ⟨a,ha⟩ := ht
    have base : (2^2 : ℕ) ≡ 1 [MOD 3] := by decide
    have out := (base.pow a).mul (show (2 : ℕ) ≡ 2 [MOD 3] by rfl)
    rw [←pow_mul,←pow_succ,show 2*a+1 = t by omega] at out
    simpa [Nat.ModEq] using out
  have t2 : 2 ∣ (2^t : ℕ) := dvd_pow_self 2 ht.pos.ne'
  have tpos : 1 ≤ (2^t : ℕ) := Nat.one_le_two_pow
  have repr : mersenne t = 6*(mersenne t / 6)+1 := by
    unfold mersenne
    omega
  have base : (2^6 : ℕ) ≡ 1 [MOD 9] := by decide
  have out := ((base.pow (mersenne t / 6)).mul
    (show (2 : ℕ) ≡ 2 [MOD 9] by rfl)).add
    (show (1 : ℕ) ≡ 1 [MOD 9] by rfl)
  rw [←pow_mul,←pow_succ,←repr] at out
  simpa [Nat.ModEq] using out

/-- Square levels whose four contributions at three come from distinct successors. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → 521 < p →
    let t := p^2
    let M := mersenne t
    let A := 2^M+1
    let C := closure A
    let V := ∏ q ∈ C, (q+1)
    (mersenne p).Prime → (M / mersenne p).Prime →
    (2^(2^t)+1).Prime → 2^(2^t)+1 ∉ C →
    23 ∉ C → 137 ∉ C → 547 ∉ C →
    2^(M-7) ∣ V → ¬ 2^(M-7+1) ∣ V →
    3^4 ∣ V → ¬ 3^5 ∣ V →
    (∀ q ∈ C, ¬ q^2 ∣ A*V) →
    (∀ q ∈ C, ¬ 9 ∣ q+1) → p ≤ B

/-- Square levels with a successor contributing at least twice at three. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → 521 < p →
    let t := p^2
    let M := mersenne t
    let A := 2^M+1
    let C := closure A
    let V := ∏ q ∈ C, (q+1)
    (mersenne p).Prime → (M / mersenne p).Prime →
    (2^(2^t)+1).Prime → 2^(2^t)+1 ∉ C →
    23 ∉ C → 137 ∉ C → 547 ∉ C →
    2^(M-7) ∣ V → ¬ 2^(M-7+1) ∣ V →
    3^4 ∣ V → ¬ 3^5 ∣ V →
    (∀ q ∈ C, ¬ q^2 ∣ A*V) →
    (∃ q ∈ C, 9 ∣ q+1) → p ≤ B

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R2.H2 := by
  classical
  rintro ⟨B₁,h₁⟩ ⟨B₂,h₂⟩
  refine ⟨(max B₁ B₂)^2,?_⟩
  intro t P ht hP e23 e137 e547 hF eF _
  dsimp only
  intro bal p hp large et hr hs _ _
  subst t
  let t := p^2
  let M := mersenne t
  let A := 2^M+1
  let k := M-7
  let V := ∏ q ∈ P, (q+1)
  let W := ∏ q ∈ P, q
  change 512 ≤ t at ht
  change A*256*V = 2^(M+1)*243*W at bal
  have hM : 7 ≤ M := by
    have lower := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      (show 3 ≤ t by omega)
    change 7 ≤ 2^t-1
    norm_num at lower
    omega
  have pr (q : ℕ) (hq : q ∈ P) : q.Prime ∧ 3 < q := by
    obtain ⟨pq,q2,q3⟩ := hP q hq
    exact ⟨pq,by have := pq.two_le; omega⟩
  have scale : A*V = (2^k*3^5)*W := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < (256:ℕ))
    calc
      _ = A*256*V := by ring
      _ = 2^(M+1)*243*W := bal
      _ = _ := by
        rw [show M+1 = k+8 by dsimp only [k]; omega,pow_add]
        ring
  have clean (q : ℕ) (pq : q.Prime) (q3 : 3 < q) : ¬ q ∣ 2^k*3^5 := by
    intro hit
    rcases pq.dvd_mul.mp hit with hit | hit
    · exact prime_not_dvd_pow pq Nat.prime_two (by omega) hit
    · exact prime_not_dvd_pow pq Nat.prime_three (by omega) hit
  have C_eq : closure (2^(mersenne (p^2))+1) = P :=
    closure_eq (show 0 < A by dsimp only [A]; positivity) pr clean scale
  have nW {q : ℕ} (pq : q.Prime) (hq : q ∉ P) : ¬ q ∣ W := by
    intro hit
    exact hq (prime_mem_of_dvd_prod (fun a ha => (pr a ha).1) pq hit)
  have n2W : ¬ (2:ℕ) ∣ W :=
    nW Nat.prime_two (by intro h; have := (pr 2 h).2; omega)
  have n3W : ¬ (3:ℕ) ∣ W :=
    nW Nat.prime_three (by intro h; have := (pr 3 h).2; omega)
  have n2A : ¬ (2:ℕ) ∣ A := by
    have ev : (2:ℕ) ∣ 2^M := dvd_pow_self 2 (by omega)
    dsimp only [A]
    omega
  have n2tail : ¬ (2:ℕ) ∣ 3^5*W := by
    intro hit
    rcases Nat.prime_two.dvd_mul.mp hit with hit | hit
    · exact prime_not_dvd_pow Nat.prime_two Nat.prime_three (by decide) hit
    · exact n2W hit
  have dyad : 2^k ∣ V ∧ ¬ 2^(k+1) ∣ V := by
    apply exact_power_left Nat.prime_two n2A n2tail
    calc
      V*A = A*V := Nat.mul_comm _ _
      _ = (2^k*3^5)*W := scale
      _ = _ := Nat.mul_assoc _ _ _
  have oddt : Odd t := (hp.odd_of_ne_two (by omega)).pow
  have residue : A % 9 = 3 := source_mod_nine oddt
  let U := A/3
  have eU : 3*U = A :=
    (Nat.mul_comm _ _).trans (Nat.div_mul_cancel (show 3 ∣ A by omega))
  have n3U : ¬ (3:ℕ) ∣ U := by
    rintro ⟨j,hj⟩
    have eq : A = 9*j := by rw [←eU,hj]; ring
    omega
  have n3tail : ¬ (3:ℕ) ∣ 2^k*W := by
    intro hit
    rcases Nat.prime_three.dvd_mul.mp hit with hit | hit
    · exact prime_not_dvd_pow Nat.prime_three Nat.prime_two (by decide) hit
    · exact n3W hit
  have tern : 3^4 ∣ V ∧ ¬ 3^5 ∣ V := by
    apply exact_power_left Nat.prime_three n3U n3tail
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < (3:ℕ))
    calc
      _ = A*V := by rw [←eU]; ring
      _ = (2^k*3^5)*W := scale
      _ = _ := by ring
  have single (q : ℕ) (hq : q ∈ P) : ¬ q^2 ∣ A*V := by
    intro hit
    obtain ⟨pq,q3⟩ := pr q hq
    have on_right : q^2 ∣ W*(2^k*3^5) := by
      rw [Nat.mul_comm W,←scale]
      exact hit
    have on_W := strip_power pq (clean q pq q3) on_right
    have no_erase : ¬ q ∣ ∏ a ∈ P.erase q, a := by
      intro hd
      exact (Finset.notMem_erase q P)
        (prime_mem_of_dvd_prod (fun a ha => (pr a (Finset.mem_of_mem_erase ha)).1) pq hd)
    change q^2 ∣ ∏ a ∈ P, a at on_W
    rw [←Finset.mul_prod_erase P (fun a : ℕ => a) hq] at on_W
    have le := Nat.le_of_dvd pq.pos (strip_power pq no_erase on_W)
    have lt : q < q^2 := by
      simpa only [pow_two,mul_one] using
        (Nat.mul_lt_mul_of_pos_left pq.one_lt pq.pos)
    exact (not_le_of_gt lt) le
  have bounded : p ≤ max B₁ B₂ := by
    by_cases repeated : ∃ q ∈ P, 9 ∣ q+1
    · have run := h₂ p hp large
      dsimp only at run
      rw [C_eq] at run
      exact (run hr hs hF eF e23 e137 e547 dyad.1 dyad.2 tern.1 tern.2 single
        repeated).trans (le_max_right _ _)
    · have run := h₁ p hp large
      dsimp only at run
      rw [C_eq] at run
      have distinct : ∀ q ∈ P, ¬ 9 ∣ q+1 := fun q hq hd => repeated ⟨q,hq,hd⟩
      exact (run hr hs hF eF e23 e137 e547 dyad.1 dyad.2 tern.1 tern.2 single
        distinct).trans (le_max_left _ _)
  exact Nat.pow_le_pow_left bounded 2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R2_H2_R1
