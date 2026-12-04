import OMAStatements.S_mo_50940

open OMA.S_mo_50940 WeierstrassCurve
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_50940.main) := by
  intro claim
  have fin := claim 0 1 (-1) (by norm_num) (by norm_num) (by norm_num)
  let t (p : Nat.Primes) : ℚˣ := Units.mk0 (p.val : ℚ) (by exact_mod_cast p.property.ne_zero)
  let E (p : Nat.Primes) := branchModel 0 1 (-1) (t p)
  have disc (p : Nat.Primes) : (E p).Δ=64*(p.val : ℚ)^6 := by
    norm_num [E,branchModel,t,WeierstrassCurve.Δ,b₂,b₄,b₆,b₈] <;> ring
  have c4 (p : Nat.Primes) : (E p).c₄=48*(p.val : ℚ)^2 := by
    norm_num [E,branchModel,t,WeierstrassCurve.c₄,b₂,b₄] <;> ring
  apply Set.infinite_of_injective_forall_mem (f := fun p => curveClass (E p)) ?_ ?_ fin
  · intro p q eq
    apply Subtype.ext
    by_contra ne
    haveI : Fact p.val.Prime := ⟨p.property⟩
    haveI : Fact q.val.Prime := ⟨q.property⟩
    obtain ⟨C,hC⟩ := Quotient.exact eq
    have ce := congrArg WeierstrassCurve.c₄ hC
    rw [variableChange_c₄,c4,c4] at ce
    let s : ℚ := ↑(C.u⁻¹)
    have hs : s≠0 := (C.u⁻¹).ne_zero
    have rat : s^4*(q.val:ℚ)^2=(p.val:ℚ)^2 := by dsimp [s]; linarith only [ce]
    have val := congrArg (padicValRat p.val) rat
    have vq : padicValRat p.val (q.val:ℚ)=0 := by exact_mod_cast padicValNat_primes ne
    have hq : (q.val:ℚ)≠0 := by exact_mod_cast q.property.ne_zero
    rw [padicValRat.mul (pow_ne_zero _ hs) (pow_ne_zero _ hq)] at val
    simp only [padicValRat.pow,vq,padicValRat.self p.property.one_lt] at val
    omega
  · intro p
    refine ⟨t p,?_,rfl⟩
    change (E p).IsElliptic
    rw [isElliptic_iff,disc,isUnit_iff_ne_zero]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (by exact_mod_cast p.property.ne_zero))
