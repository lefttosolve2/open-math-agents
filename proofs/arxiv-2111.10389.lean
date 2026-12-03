import OMAStatements.S_arxiv_2111_10389
import Mathlib

private def Chart (R : Type*) [CommRing R] := (R × R) ⊕ ({s : R // ¬ IsUnit s} × R)

private lemma unitrow {R : Type*} [CommRing R] [IsLocalRing R] (t b : R) : IsUnit (1-t*b) ∨ IsUnit b := by
  by_cases h : IsUnit b
  · exact Or.inr h
  · exact Or.inl (IsLocalRing.isUnit_or_isUnit_one_sub_self (t*b) |>.resolve_left (fun hu => h (isUnit_of_mul_isUnit_right hu)))

private lemma mat_ext2 {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R} (h₁ : A 0 0 = B 0 0) (h₂ : A 0 1 = B 0 1) (h₃ : A 1 0 = B 1 0) (h₄ : A 1 1 = B 1 1) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

private def coords {R : Type*} [CommRing R] (q : Chart R) : Matrix (Fin 2) (Fin 2) R :=
  match q with
  | .inl (t,b) => !![1-t*b,b;t*(1-t*b),t*b]
  | .inr (s,c) => !![s.val*c,s.val*(1-s.val*c);c,1-s.val*c]

private lemma injcoords {R : Type*} [CommRing R] [IsLocalRing R] : Function.Injective (@coords R _) := by
  rintro (⟨t,b⟩|⟨s,c⟩) (⟨u,e⟩|⟨v,f⟩) h
  all_goals
    have A := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 0) h
    have B := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 1) h
    have C := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 1 0) h
    have E := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 1 1) h
    simp [coords] at A B C E
  · subst e
    have ht : t = u := by linear_combination C + (t+u)*E
    rw [ht]
  · rcases unitrow t b with ha|hb
    · exact False.elim (v.property (isUnit_of_mul_isUnit_left (A ▸ ha)))
    · exact False.elim (v.property (isUnit_of_mul_isUnit_left (B ▸ hb)))
  · rcases unitrow u e with ha|hb
    · exact False.elim (s.property (isUnit_of_mul_isUnit_left (A.symm ▸ ha)))
    · exact False.elim (s.property (isUnit_of_mul_isUnit_left (B.symm ▸ hb)))
  · subst f
    have hs : s.val = v.val := by linear_combination B + (s.val+v.val)*A
    rw [Subtype.ext hs]

private def aff {R : Type*} [CommRing R] (u : Rˣ) (M : Matrix (Fin 2) (Fin 2) R) := (1 : Matrix (Fin 2) (Fin 2) R) + (u:R) • M

private lemma surcoords {R : Type*} [CommRing R] [IsLocalRing R] (a b c d : R) (he : a*d=b*c) (ht : a+d=1) : ∃ q : Chart R, coords q = !![a,b;c,d] := by
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    let t := (↑u⁻¹ : R)*c
    have h₁ : t*(u:R)=c := by rw [show t*(u:R) = ((↑u⁻¹:R)*u)*c by dsimp [t]; ring]; simp
    have h₂ : t*b=d := u.isUnit.mul_left_cancel (by linear_combination b*h₁ - he)
    refine ⟨.inl (t,b), mat_ext2 ?_ rfl ?_ ?_⟩ <;> simp [coords,h₂,show 1-d=(u:R) by linear_combination -ht,h₁]
  by_cases hb : IsUnit b
  · obtain ⟨u,rfl⟩ := hb
    let t := (↑u⁻¹ : R)*d
    have h₂ : t*(u:R)=d := by rw [show t*(u:R) = ((↑u⁻¹:R)*u)*d by dsimp [t]; ring]; simp
    have h₁ : t*a=c := u.isUnit.mul_left_cancel (by linear_combination a*h₂ + he)
    refine ⟨.inl (t,u), mat_ext2 ?_ rfl ?_ ?_⟩ <;> simp [coords,h₂,show 1-d=a by linear_combination -ht,h₁]
  have hd : IsUnit d := by rw [show d=1-a by linear_combination ht]; exact (IsLocalRing.isUnit_or_isUnit_one_sub_self a).resolve_left ha
  obtain ⟨u,rfl⟩ := hd
  let s := (↑u⁻¹ : R)*b
  have h₂ : s*(u:R)=b := by rw [show s*(u:R) = ((↑u⁻¹:R)*u)*b by dsimp [s]; ring]; simp
  have h₁ : s*c=a := u.isUnit.mul_left_cancel (by linear_combination c*h₂ - he)
  have hs : ¬ IsUnit s := fun h => hb (h₂ ▸ h.mul u.isUnit)
  refine ⟨.inr (⟨s,hs⟩,c), mat_ext2 ?_ ?_ rfl ?_⟩ <;> simp [coords,h₁,show 1-a=(u:R) by linear_combination -ht,h₂]

private lemma affcond {R : Type*} [CommRing R] (u : Rˣ) (a b c d : R) : let M := aff u !![a,b;c,d]; (M.det = 1+(u:R) ∧ (M-1).det=0) ↔ (a*d=b*c ∧ a+d=1) := by
  dsimp only
  simp only [aff, add_sub_cancel_left, Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  norm_num
  constructor
  · rintro ⟨h,j⟩
    have he : a*d=b*c := (u.isUnit.mul u.isUnit).mul_left_cancel (by linear_combination j)
    exact ⟨he,u.isUnit.mul_left_cancel (by linear_combination h-j)⟩
  · rintro ⟨h,j⟩
    constructor
    · linear_combination (u:R)^2*h + (u:R)*j
    · linear_combination (u:R)^2*h

private lemma countEq {R : Type*} [CommRing R] [IsLocalRing R] (u : Rˣ) : Nat.card {M : Matrix (Fin 2) (Fin 2) R // M.det=1+(u:R) ∧ (M-1).det=0} = Nat.card (Chart R) := by
  classical
  let F (q : Chart R) : {M : Matrix (Fin 2) (Fin 2) R // M.det=1+(u:R) ∧ (M-1).det=0} := ⟨aff u (coords q), by
    rcases q with ⟨t,b⟩|⟨s,c⟩ <;> apply (affcond _ _ _ _ _).2 <;> constructor <;> ring⟩
  apply Nat.card_congr (Equiv.ofBijective F ?_).symm
  constructor
  · intro x y h
    apply injcoords
    ext i j
    apply u.isUnit.mul_left_cancel
    exact add_left_cancel (congrArg (fun z => z.val i j) h)
  · rintro ⟨M,h⟩
    let N := (↑u⁻¹ : R) • (M-1)
    have hn : aff u N=M := by simp [aff,N,smul_smul]
    have he : !![N 0 0,N 0 1;N 1 0,N 1 1]=N := mat_ext2 rfl rfl rfl rfl
    have H := (affcond u (N 0 0) (N 0 1) (N 1 0) (N 1 1)).1 (by rwa [he,hn])
    obtain ⟨q,hq⟩ := surcoords _ _ _ _ H.1 H.2
    exact ⟨q,Subtype.ext (by change aff u (coords q)=M; rw [hq,he,hn])⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_10389.main := by
  classical
  intro p hp k hk D _ h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  let f := ZMod.castHom (dvd_pow_self p (by omega : k+1 ≠ 0)) (ZMod p)
  have hu (x : ZMod (p^(k+1))) (hx : f x ≠ 0) : IsUnit x := by
    rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    apply hx
    rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff]
    exact hd
  letI : Nontrivial (ZMod (p^(k+1))) := ZMod.nontrivial_iff.mpr (ne_of_gt (one_lt_pow₀ hp.one_lt (by omega)))
  letI : IsLocalRing (ZMod (p^(k+1))) := IsLocalRing.of_isUnit_or_isUnit_one_sub_self (fun x => by
    by_cases hx : f x = 0
    · right; apply hu; simp [map_sub,hx]
    · exact Or.inl (hu x hx))
  have hh : IsUnit (D-1) := by simpa using h.neg
  obtain ⟨v,hv⟩ := hh
  rw [show D = 1+(v:ZMod (p^(k+1))) by rw [hv]; ring,countEq]
  unfold Chart
  rw [Nat.card_sum,Nat.card_prod,Nat.card_prod]
  simp only [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,ZMod.card]
  let eqv : (ZMod (p^(k+1)))ˣ ≃ {x : ZMod (p^(k+1)) // IsUnit x} := ⟨fun x => ⟨x,x.isUnit⟩,fun x => x.property.unit,fun x => Units.ext x.isUnit.unit_spec,fun x => Subtype.ext x.property.unit_spec⟩
  rw [← Fintype.card_congr eqv,ZMod.card_units_eq_totient,Nat.totient_prime_pow hp (by omega)]
  simp only [Nat.add_sub_cancel]
  have hsub : p^(k+1)-p^k*(p-1)=p^k := by rw [pow_succ,← Nat.mul_sub,show p-(p-1)=1 by have := hp.pos; omega,mul_one]
  rw [hsub,show 2*(k+1)-1=k+(k+1) by omega,pow_add,pow_succ]; ring
