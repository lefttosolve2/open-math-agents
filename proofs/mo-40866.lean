import OMAStatements.S_mo_40866
import Mathlib

def o14E40866 (n : ℤ) : List (Fin 2) :=
  List.replicate n.toNat 0 ++ List.replicate ((-n).toNat + 1) 1

lemma o14E40866_inj : Function.Injective o14E40866 := by
  intro a b h
  have h0 := congrArg (List.count 0) h
  have h1 := congrArg (List.count 1) h
  simp [o14E40866, List.count_replicate] at h0 h1
  omega

lemma o14E40866_lexA (k : ℕ) :
    List.Lex (· < ·) (List.replicate (k+1) (0 : Fin 2) ++ [1]) (List.replicate k 0 ++ [1]) := by
  induction k with
  | zero => exact List.Lex.rel (by decide)
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, List.replicate_succ, List.cons_append]
    exact List.Lex.cons ih

lemma o14E40866_lexB (m : ℕ) :
    List.Lex (· < ·) (List.replicate (m+1) (1 : Fin 2)) (List.replicate (m+2) 1) := by
  induction m with
  | zero => exact List.Lex.cons List.Lex.nil
  | succ m ih =>
    rw [List.replicate_succ, List.replicate_succ (n := m + 2)]
    exact List.Lex.cons ih

lemma o14E40866_lex (n : ℤ) : List.Lex (· < ·) (o14E40866 (n+1)) (o14E40866 n) := by
  rcases n with k | m
  · rw [Int.ofNat_eq_coe]
    have h1 : ((k:ℤ) + 1).toNat = k+1 := by omega
    have h2 : (-((k:ℤ) + 1)).toNat = 0 := by omega
    have h3 : ((k:ℤ)).toNat = k := by omega
    have h4 : (-((k:ℤ))).toNat = 0 := by omega
    simp only [o14E40866, h1, h2, h3, h4]
    exact o14E40866_lexA k
  · rw [Int.negSucc_eq]
    have h1 : ((-((m:ℤ)+1)) + 1).toNat = 0 := by omega
    have h2 : (-((-((m:ℤ)+1)) + 1)).toNat = m := by omega
    have h3 : ((-((m:ℤ)+1))).toNat = 0 := by omega
    have h4 : (-((-((m:ℤ)+1)))).toNat = m + 1 := by omega
    simp only [o14E40866, h1, h2, h3, h4, List.replicate_zero, List.nil_append]
    exact o14E40866_lexB m

lemma o14E40866_zp (n m : ℤ) : ((Equiv.addRight (1:ℤ)) ^ n) m = m + n := by
  induction n using Int.induction_on generalizing m with
  | zero => simp
  | succ n ih => rw [zpow_add_one, Equiv.Perm.mul_apply, ih]; simp; ring
  | pred n ih => rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]; simp; ring

open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_40866.main := by
  let f : ℤ ≃ Set.range o14E40866 := Equiv.ofInjective _ o14E40866_inj
  let ρ : Multiplicative ℤ →* Equiv.Perm (List (Fin 2)) :=
    (Equiv.Perm.extendDomainHom f).comp (zpowersHom (Equiv.Perm ℤ) (Equiv.addRight 1))
  have hρ : ∀ g : Multiplicative ℤ, ρ g (o14E40866 0) = o14E40866 (Multiplicative.toAdd g) := by
    intro g
    have : o14E40866 0 = (f 0 : List (Fin 2)) := rfl
    rw [this]
    simp only [ρ, MonoidHom.comp_apply, Equiv.Perm.extendDomainHom_apply, zpowersHom_apply,
      Equiv.Perm.extendDomain_apply_image]
    rw [o14E40866_zp]
    simp [f]
  refine ⟨ρ, o14E40866 0, ?_⟩
  rintro ⟨u, ⟨g, hg⟩, hmin⟩
  rw [hρ] at hg
  subst hg
  set n := Multiplicative.toAdd g
  have hv := hmin (o14E40866 (n+1)) ⟨Multiplicative.ofAdd (n+1), by rw [hρ]; rfl⟩
    (fun h => by have := o14E40866_inj h; omega)
  exact asymm hv (o14E40866_lex n)
