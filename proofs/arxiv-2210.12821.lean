import OMAStatements.S_arxiv_2210_12821

open Set

private def roots {K : Type} [Field K] (b : K) := {t : K | t^3-3*b*t^2-1=0}

private lemma factor_roots {K : Type} [Field K] (h3 : (3:K) ≠ 0) (b : K)
    (hb : 1+4*b^3=0) : roots b = {-b,2*b} ∧ -b ≠ 2*b := by
  have hb0 : b ≠ 0 := by intro he; simp [he] at hb
  constructor
  · ext t
    have he : t^3-3*b*t^2-1 = (t+b)*(t-2*b)^2 := by linear_combination -hb
    change (t^3-3*b*t^2-1=0) ↔ t ∈ ({-b,2*b} : Set K)
    rw [he]
    simp only [ mul_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0),
      mem_insert_iff, mem_singleton_iff, sub_eq_zero, add_eq_zero_iff_eq_neg]
  · intro he
    apply mul_ne_zero h3 hb0
    linear_combination -he

private lemma two_roots {K : Type} [Field K] (b : K) (h : (roots b).ncard = 2) :
    1+4*b^3=0 := by
  obtain ⟨x,y,hxy,hset⟩ := ncard_eq_two.mp h
  have hm (z : K) : z^3-3*b*z^2-1=0 ↔ z=x ∨ z=y := by
    change z ∈ roots b ↔ _
    rw [hset]; simp
  have hx := (hm x).mpr (Or.inl rfl)
  have hy := (hm y).mpr (Or.inr rfl)
  have h3 : (3:K) ≠ 0 := by
    intro he
    apply hxy
    apply sub_eq_zero.mp
    apply (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp
    linear_combination hx-hy + (b*(x^2-y^2)-x*y*(x-y))*he
  have hq : x^2+x*y+y^2-3*b*(x+y)=0 := by
    apply (mul_eq_zero.mp (show (x-y)*(x^2+x*y+y^2-3*b*(x+y))=0 by linear_combination hx-hy)).resolve_left (sub_ne_zero.mpr hxy)
  have hw : (3*b-x-y)^3-3*b*(3*b-x-y)^2-1=0 := by
    linear_combination hx+(3*b-2*x-y)*hq
  have repeated (a c : K) (ha : a^3-3*b*a^2-1=0)
      (h : a^2+a*c+c^2-3*b*(a+c)=0) (hh : 3*b-a-c=a) : 1+4*b^3=0 := by
    have hc : c=3*b-2*a := by linear_combination -hh
    subst c
    have hp : 3*a*(a-2*b)=0 := by linear_combination h
    have ha0 : a ≠ 0 := by intro hz; simp [hz] at ha
    have he := (mul_eq_zero.mp hp).resolve_left (mul_ne_zero h3 ha0)
    rw [sub_eq_zero.mp he] at ha
    linear_combination -ha
  rcases (hm _).mp hw with h | h
  · exact repeated x y hx hq h
  · apply repeated y x hy
    · linear_combination hq
    · linear_combination h

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_12821.main := by
  classical
  refine ⟨?_,?_,fun K _ h b hb => factor_roots h b hb⟩
  · intro K _ _ h2 hq
    have h3 : (3:K) ≠ 0 := by
      intro he
      have ho : addOrderOf (1:K) = 3 := addOrderOf_eq_prime (by simpa using he) one_ne_zero
      have hdiv : 3 ∣ Fintype.card K := ho ▸ (addOrderOf_dvd_card (x := (1:K)))
      omega
    have hc : (Nat.card Kˣ).Coprime 3 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_units, Nat.coprime_comm,
        (by decide : Nat.Prime 3).coprime_iff_not_dvd]
      omega
    have h4 : (4:K) ≠ 0 := by simpa [show (4:K)=2*2 by ring] using mul_ne_zero h2 h2
    let u := Units.mk0 (-(1:K)/4) (by exact div_ne_zero (neg_ne_zero.mpr one_ne_zero) h4)
    obtain ⟨c,hc'⟩ := hc.pow_left_bijective.2 u
    have hcube : (c:K)^3 = -1/4 := congrArg Units.val hc'
    apply ncard_eq_one.mpr
    refine ⟨(c:K),Set.ext (fun b => ?_)⟩
    change (roots b).ncard = 2 ↔ b = (c:K)
    constructor
    · intro hh
      have hb := two_roots b hh
      have hb0 : b ≠ 0 := by intro hz; simp [hz] at hb
      apply congrArg Units.val (hc.pow_left_bijective.1 (a₁ := Units.mk0 b hb0) (a₂ := c) ?_)
      apply Units.ext
      change b^3 = (c:K)^3
      rw [hcube,eq_div_iff h4]
      linear_combination hb
    · rintro rfl
      have hf := factor_roots h3 (c:K) (by linear_combination (eq_div_iff h4).mp hcube)
      rw [hf.1, ncard_pair hf.2]
  · intro K _ _ _ _ hnc
    change {b : K | (roots b).ncard = 2}.ncard = 0
    suffices he : {b : K | (roots b).ncard = 2} = ∅ by rw [he]; simp
    apply eq_empty_iff_forall_notMem.mpr
    intro b hb
    exact hnc ⟨-2*b,by linear_combination -2 * (two_roots b hb)⟩
