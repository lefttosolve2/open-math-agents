import OMAStatements.S_mo_123053

open TensorProduct

noncomputable section

namespace OMA.P_mo_123053

private abbrev k := ZMod 2
private abbrev R := Polynomial k

private lemma two_R : (2 : R) = 0 := by
  rw [← map_ofNat Polynomial.C 2, show (2 : k) = 0 from rfl, map_zero]

private lemma add_self_R (r : R) : r + r = 0 := by
  rw [← two_mul, two_R, zero_mul]

private lemma add_self_k (a : k) : a + a = 0 := CharTwo.add_self_eq_zero a

private structure BAlg (S : Type) (t : S) where
  c0 : S
  c1 : S
  c2 : S
  c3 : S
  deriving DecidableEq

private lemma BAlg.ext {S : Type} {t : S} {a b : BAlg S t}
    (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) (h3 : a.c3 = b.c3) : a = b := by
  cases a; cases b; congr

private def mulBAlg {S : Type} [CommRing S] (t : S) (a b : BAlg S t) : BAlg S t :=
  ⟨a.c0 * b.c0, a.c0 * b.c1 + a.c1 * b.c0,
   a.c0 * b.c2 + a.c2 * b.c0 + t * a.c1 * b.c1,
   a.c0 * b.c3 + a.c3 * b.c0 + a.c1 * b.c2 + a.c2 * b.c1⟩

section BAlgInstances
variable {S : Type} [CommRing S] {t : S}

private instance : Add (BAlg S t) := ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3⟩⟩
private instance : Zero (BAlg S t) := ⟨⟨0, 0, 0, 0⟩⟩
private instance : Neg (BAlg S t) := ⟨fun a => ⟨-a.c0, -a.c1, -a.c2, -a.c3⟩⟩
private instance : Sub (BAlg S t) := ⟨fun a b => ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3⟩⟩
private instance : Mul (BAlg S t) := ⟨mulBAlg t⟩
private instance : One (BAlg S t) := ⟨⟨1, 0, 0, 0⟩⟩
private lemma BAlg_add (a b : BAlg S t) : a + b = ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3⟩ := rfl
private lemma BAlg_zero : (0 : BAlg S t) = ⟨0, 0, 0, 0⟩ := rfl
private lemma BAlg_sub (a b : BAlg S t) : a - b = ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3⟩ := rfl
private lemma BAlg_mul (a b : BAlg S t) : a * b = mulBAlg t a b := rfl
private lemma BAlg_one : (1 : BAlg S t) = ⟨1, 0, 0, 0⟩ := rfl

private instance : CommRing (BAlg S t) where
  add := (· + ·); zero := 0; neg := (-·); sub := (· - ·); mul := (· * ·); one := 1
  nsmul := nsmulRec; zsmul := zsmulRec; npow := npowRec
  natCast n := ⟨n, 0, 0, 0⟩; intCast n := ⟨n, 0, 0, 0⟩
  add_assoc _ _ _ := BAlg.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := BAlg.ext (zero_add _) (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := BAlg.ext (add_zero _) (add_zero _) (add_zero _) (add_zero _)
  neg_add_cancel _ := BAlg.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := BAlg.ext (add_comm _ _) (add_comm _ _) (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := BAlg.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  natCast_zero := BAlg.ext Nat.cast_zero rfl rfl rfl
  natCast_succ _ := BAlg.ext (Nat.cast_succ _) (add_zero 0).symm (add_zero 0).symm (add_zero 0).symm
  intCast_ofNat _ := BAlg.ext (Int.cast_natCast _) rfl rfl rfl
  intCast_negSucc _ := BAlg.ext (Int.cast_negSucc _) neg_zero.symm neg_zero.symm neg_zero.symm
  mul_assoc _ _ _ := by apply BAlg.ext <;> simp [BAlg_mul, mulBAlg] <;> ring
  one_mul _ := by apply BAlg.ext <;> simp [BAlg_mul, BAlg_one, mulBAlg]
  mul_one _ := by apply BAlg.ext <;> simp [BAlg_mul, BAlg_one, mulBAlg]
  left_distrib _ _ _ := by apply BAlg.ext <;> simp [BAlg_add, BAlg_mul, mulBAlg] <;> ring
  right_distrib _ _ _ := by apply BAlg.ext <;> simp [BAlg_add, BAlg_mul, mulBAlg] <;> ring
  zero_mul _ := by apply BAlg.ext <;> simp [BAlg_zero, BAlg_mul, mulBAlg]
  mul_zero _ := by apply BAlg.ext <;> simp [BAlg_zero, BAlg_mul, mulBAlg]
  mul_comm _ _ := by apply BAlg.ext <;> simp [BAlg_mul, mulBAlg] <;> ring

private instance : Algebra S (BAlg S t) := RingHom.toAlgebra
  { toFun := fun r => ⟨r, 0, 0, 0⟩, map_one' := rfl,
    map_mul' := fun _ _ => by apply BAlg.ext <;> simp [BAlg_mul, mulBAlg],
    map_zero' := rfl, map_add' := fun _ _ => by apply BAlg.ext <;> simp [BAlg_add] }

private lemma algebraMap_BAlg (r : S) : algebraMap S (BAlg S t) r = ⟨r, 0, 0, 0⟩ := rfl
private lemma BAlg_smul (r : S) (a : BAlg S t) : r • a = ⟨r * a.c0, r * a.c1, r * a.c2, r * a.c3⟩ := by
  rw [Algebra.smul_def, algebraMap_BAlg, BAlg_mul, mulBAlg]; apply BAlg.ext <;> simp

private def eBAlg : BAlg S t ≃ₗ[S] (Fin 4 → S) where
  toFun a := ![a.c0, a.c1, a.c2, a.c3]; invFun v := ⟨v 0, v 1, v 2, v 3⟩
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> simp [BAlg_smul]
  left_inv _ := rfl; right_inv v := by ext i; fin_cases i <;> rfl

end BAlgInstances

private abbrev B := BAlg R Polynomial.X
private abbrev BFin (t : k) := BAlg k t

private instance : Module.Free R B := Module.Free.of_equiv eBAlg.symm
private instance : Module.Finite R B := Module.Finite.equiv eBAlg.symm
private instance (t : k) : Fintype (BFin t) := Fintype.ofEquiv (Fin 4 → k) eBAlg.symm.toEquiv

private def yB : B := ⟨0, 1, 0, 0⟩
private def xB : B := ⟨0, 0, 1, 0⟩
private def xyB : B := ⟨0, 0, 0, 1⟩

private def mkSub (p : B → Prop) (hz : p 0) (ha : ∀ {a b}, p a → p b → p (a + b))
    (hs : ∀ (r : R) {a}, p a → p (r • a)) : Submodule R B :=
  { carrier := p, zero_mem' := hz, add_mem' := ha, smul_mem' := hs }

private def 𝒜 : ℕ → Submodule R B
  | 0 => mkSub (fun a => a.c1 = 0 ∧ a.c2 = 0 ∧ a.c3 = 0) ⟨rfl, rfl, rfl⟩
      (fun ha hb => ⟨by simp [BAlg_add, ha.1, hb.1], by simp [BAlg_add, ha.2.1, hb.2.1], by simp [BAlg_add, ha.2.2, hb.2.2]⟩)
      (fun r _ ha => ⟨by simp [BAlg_smul, ha.1], by simp [BAlg_smul, ha.2.1], by simp [BAlg_smul, ha.2.2]⟩)
  | 1 => mkSub (fun a => a.c0 = 0 ∧ a.c2 = 0 ∧ a.c3 = 0) ⟨rfl, rfl, rfl⟩
      (fun ha hb => ⟨by simp [BAlg_add, ha.1, hb.1], by simp [BAlg_add, ha.2.1, hb.2.1], by simp [BAlg_add, ha.2.2, hb.2.2]⟩)
      (fun r _ ha => ⟨by simp [BAlg_smul, ha.1], by simp [BAlg_smul, ha.2.1], by simp [BAlg_smul, ha.2.2]⟩)
  | 2 => mkSub (fun a => a.c0 = 0 ∧ a.c1 = 0 ∧ a.c3 = 0) ⟨rfl, rfl, rfl⟩
      (fun ha hb => ⟨by simp [BAlg_add, ha.1, hb.1], by simp [BAlg_add, ha.2.1, hb.2.1], by simp [BAlg_add, ha.2.2, hb.2.2]⟩)
      (fun r _ ha => ⟨by simp [BAlg_smul, ha.1], by simp [BAlg_smul, ha.2.1], by simp [BAlg_smul, ha.2.2]⟩)
  | 3 => mkSub (fun a => a.c0 = 0 ∧ a.c1 = 0 ∧ a.c2 = 0) ⟨rfl, rfl, rfl⟩
      (fun ha hb => ⟨by simp [BAlg_add, ha.1, hb.1], by simp [BAlg_add, ha.2.1, hb.2.1], by simp [BAlg_add, ha.2.2, hb.2.2]⟩)
      (fun r _ ha => ⟨by simp [BAlg_smul, ha.1], by simp [BAlg_smul, ha.2.1], by simp [BAlg_smul, ha.2.2]⟩)
  | _ + 4 => ⊥

private lemma mem_𝒜_0 (a : B) : a ∈ 𝒜 0 ↔ a.c1 = 0 ∧ a.c2 = 0 ∧ a.c3 = 0 := Iff.rfl
private lemma mem_𝒜_1 (a : B) : a ∈ 𝒜 1 ↔ a.c0 = 0 ∧ a.c2 = 0 ∧ a.c3 = 0 := Iff.rfl
private lemma mem_𝒜_2 (a : B) : a ∈ 𝒜 2 ↔ a.c0 = 0 ∧ a.c1 = 0 ∧ a.c3 = 0 := Iff.rfl
private lemma mem_𝒜_3 (a : B) : a ∈ 𝒜 3 ↔ a.c0 = 0 ∧ a.c1 = 0 ∧ a.c2 = 0 := Iff.rfl
private lemma mem_𝒜_ge4 {n : ℕ} (hn : 4 ≤ n) (a : B) : a ∈ 𝒜 n ↔ a = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact Submodule.mem_bot R

private lemma A0_eq_span : 𝒜 0 = Submodule.span R {1} := by
  ext a; constructor
  · intro ha; rw [show a = a.c0 • (1 : B) by apply BAlg.ext <;> simp [BAlg_smul, BAlg_one, ha.1, ha.2.1, ha.2.2]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · intro ha; rw [Submodule.mem_span_singleton] at ha; rcases ha with ⟨r, rfl⟩
    exact ⟨by simp [BAlg_smul, BAlg_one], by simp [BAlg_smul, BAlg_one], by simp [BAlg_smul, BAlg_one]⟩

private lemma mem_𝒜_iff (n : ℕ) (a : B) :
    a ∈ 𝒜 n ↔ (match n with
      | 0 => a.c1 = 0 ∧ a.c2 = 0 ∧ a.c3 = 0
      | 1 => a.c0 = 0 ∧ a.c2 = 0 ∧ a.c3 = 0
      | 2 => a.c0 = 0 ∧ a.c1 = 0 ∧ a.c3 = 0
      | 3 => a.c0 = 0 ∧ a.c1 = 0 ∧ a.c2 = 0
      | _ + 4 => a = 0) := by
  rcases n with _ | _ | _ | _ | n <;> exact Iff.rfl

private instance : SetLike.GradedMonoid 𝒜 where
  one_mem := ⟨rfl, rfl, rfl⟩
  mul_mem {i j} a b ha hb := by
    rw [mem_𝒜_iff] at ha hb ⊢
    rcases i with _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | j <;>
      dsimp only at ha hb ⊢ <;>
      first
      | (subst ha; exact zero_mul b)
      | (subst hb; exact mul_zero a)
      | (apply BAlg.ext <;> simp [BAlg_mul, BAlg_zero, mulBAlg, ha, hb])
      | simp [BAlg_mul, mulBAlg, ha, hb]

private instance : GradedAlgebra 𝒜 where
  decompose' a :=
    DirectSum.of (fun i => 𝒜 i) 0 ⟨⟨a.c0, 0, 0, 0⟩, rfl, rfl, rfl⟩ +
    DirectSum.of (fun i => 𝒜 i) 1 ⟨⟨0, a.c1, 0, 0⟩, rfl, rfl, rfl⟩ +
    DirectSum.of (fun i => 𝒜 i) 2 ⟨⟨0, 0, a.c2, 0⟩, rfl, rfl, rfl⟩ +
    DirectSum.of (fun i => 𝒜 i) 3 ⟨⟨0, 0, 0, a.c3⟩, rfl, rfl, rfl⟩
  left_inv a := by apply BAlg.ext <;> simp [DirectSum.coeAddMonoidHom, BAlg_add]
  right_inv x := by
    let d := fun a : B =>
      DirectSum.of (fun i => 𝒜 i) 0 ⟨⟨a.c0, 0, 0, 0⟩, rfl, rfl, rfl⟩ +
      DirectSum.of (fun i => 𝒜 i) 1 ⟨⟨0, a.c1, 0, 0⟩, rfl, rfl, rfl⟩ +
      DirectSum.of (fun i => 𝒜 i) 2 ⟨⟨0, 0, a.c2, 0⟩, rfl, rfl, rfl⟩ +
      DirectSum.of (fun i => 𝒜 i) 3 ⟨⟨0, 0, 0, a.c3⟩, rfl, rfl, rfl⟩
    change d (DirectSum.coeAddMonoidHom 𝒜 x) = x
    have h0 : (⟨⟨(0 : R), 0, 0, 0⟩, rfl, rfl, rfl⟩ : 𝒜 0) = 0 := Subtype.ext rfl
    have h1 : (⟨⟨0, (0 : R), 0, 0⟩, rfl, rfl, rfl⟩ : 𝒜 1) = 0 := Subtype.ext rfl
    have h2 : (⟨⟨0, 0, (0 : R), 0⟩, rfl, rfl, rfl⟩ : 𝒜 2) = 0 := Subtype.ext rfl
    have h3 : (⟨⟨0, 0, 0, (0 : R)⟩, rfl, rfl, rfl⟩ : 𝒜 3) = 0 := Subtype.ext rfl
    induction x using DirectSum.induction_on with
    | zero => simp [d, BAlg_zero, h0, h1, h2, h3]
    | of i xi =>
      rcases xi with ⟨x, hx⟩; rw [DirectSum.coeAddMonoidHom_of]
      rcases i with _ | _ | _ | _ | i
      · rw [mem_𝒜_0] at hx
        have he : (⟨⟨x.c0, 0, 0, 0⟩, rfl, rfl, rfl⟩ : 𝒜 0) = ⟨x, hx⟩ :=
          Subtype.ext (BAlg.ext rfl hx.1.symm hx.2.1.symm hx.2.2.symm)
        simp [d, hx.1, hx.2.1, hx.2.2, he, h1, h2, h3]
      · rw [mem_𝒜_1] at hx
        have he : (⟨⟨0, x.c1, 0, 0⟩, rfl, rfl, rfl⟩ : 𝒜 1) = ⟨x, hx⟩ :=
          Subtype.ext (BAlg.ext hx.1.symm rfl hx.2.1.symm hx.2.2.symm)
        simp [d, hx.1, hx.2.1, hx.2.2, he, h0, h2, h3]
      · rw [mem_𝒜_2] at hx
        have he : (⟨⟨0, 0, x.c2, 0⟩, rfl, rfl, rfl⟩ : 𝒜 2) = ⟨x, hx⟩ :=
          Subtype.ext (BAlg.ext hx.1.symm hx.2.1.symm rfl hx.2.2.symm)
        simp [d, hx.1, hx.2.1, hx.2.2, he, h0, h1, h3]
      · rw [mem_𝒜_3] at hx
        have he : (⟨⟨0, 0, 0, x.c3⟩, rfl, rfl, rfl⟩ : 𝒜 3) = ⟨x, hx⟩ :=
          Subtype.ext (BAlg.ext hx.1.symm hx.2.1.symm hx.2.2.symm rfl)
        simp [d, hx.1, hx.2.1, hx.2.2, he, h0, h1, h2]
      · have hx0 : x = 0 := (mem_𝒜_ge4 (by omega) x).mp hx
        subst hx0
        have h4 : (⟨0, hx⟩ : 𝒜 (i + 4)) = 0 := Subtype.ext rfl
        rw [h4, map_zero]
        simp [d, BAlg_zero, h0, h1, h2, h3]
    | add _ _ hx hy =>
      rw [map_add]
      have hadd : ∀ u v : B, d (u + v) = d u + d v := fun u v => by
        dsimp [d]; simp only [BAlg_add]
        have m0 : (⟨⟨u.c0 + v.c0, 0, 0, 0⟩, rfl, rfl, rfl⟩ : 𝒜 0) =
            ⟨⟨u.c0, 0, 0, 0⟩, rfl, rfl, rfl⟩ + ⟨⟨v.c0, 0, 0, 0⟩, rfl, rfl, rfl⟩ := Subtype.ext rfl
        have m1 : (⟨⟨0, u.c1 + v.c1, 0, 0⟩, rfl, rfl, rfl⟩ : 𝒜 1) =
            ⟨⟨0, u.c1, 0, 0⟩, rfl, rfl, rfl⟩ + ⟨⟨0, v.c1, 0, 0⟩, rfl, rfl, rfl⟩ := Subtype.ext rfl
        have m2 : (⟨⟨0, 0, u.c2 + v.c2, 0⟩, rfl, rfl, rfl⟩ : 𝒜 2) =
            ⟨⟨0, 0, u.c2, 0⟩, rfl, rfl, rfl⟩ + ⟨⟨0, 0, v.c2, 0⟩, rfl, rfl, rfl⟩ := Subtype.ext rfl
        have m3 : (⟨⟨0, 0, 0, u.c3 + v.c3⟩, rfl, rfl, rfl⟩ : 𝒜 3) =
            ⟨⟨0, 0, 0, u.c3⟩, rfl, rfl, rfl⟩ + ⟨⟨0, 0, 0, v.c3⟩, rfl, rfl, rfl⟩ := Subtype.ext rfl
        rw [m0, m1, m2, m3, map_add, map_add, map_add, map_add]; abel
      rw [hadd, hx, hy]

private def counitB : B →ₗ[R] R where
  toFun a := a.c0; map_add' _ _ := rfl; map_smul' _ _ := by simp [BAlg_smul]

private def comulB : B →ₗ[R] B ⊗[R] B where
  toFun a := a.c0 • (1 ⊗ₜ[R] 1) + a.c1 • (yB ⊗ₜ[R] 1 + 1 ⊗ₜ[R] yB) +
    a.c2 • (xB ⊗ₜ[R] 1 + 1 ⊗ₜ[R] xB) + a.c3 • (xyB ⊗ₜ[R] 1 + xB ⊗ₜ[R] yB + yB ⊗ₜ[R] xB + 1 ⊗ₜ[R] xyB)
  map_add' _ _ := by simp only [BAlg_add, add_smul]; module
  map_smul' _ _ := by simp only [BAlg_smul, smul_add, smul_smul, RingHom.id_apply]

private lemma B_decomp (a : B) :
    a = a.c0 • (1 : B) + a.c1 • yB + a.c2 • xB + a.c3 • xyB := by
  apply BAlg.ext <;> simp [BAlg_add, BAlg_smul, BAlg_one, yB, xB, xyB]

private instance : Coalgebra R B where
  comul := comulB; counit := counitB
  coassoc := by
    apply LinearMap.ext; intro a
    simp [comulB, BAlg_one, yB, xB, xyB, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      TensorProduct.tmul_add, TensorProduct.add_tmul, TensorProduct.assoc]; module
  rTensor_counit_comp_comul := by
    apply LinearMap.ext; intro a
    simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, comulB, counitB, map_add, map_smul,
      LinearMap.coe_mk, AddHom.coe_mk, BAlg_one, yB, xB, xyB, TensorProduct.zero_tmul,
      add_zero, zero_add]
    conv_rhs => rw [B_decomp a]
    simp [TensorProduct.tmul_add, TensorProduct.tmul_smul, BAlg_one, yB, xB, xyB]
  lTensor_counit_comp_comul := by
    apply LinearMap.ext; intro a
    simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, comulB, counitB, map_add, map_smul,
      LinearMap.coe_mk, AddHom.coe_mk, BAlg_one, yB, xB, xyB, TensorProduct.tmul_zero, add_zero]
    conv_rhs => rw [B_decomp a]
    simp [BAlg_one, yB, xB, xyB]

private instance : Coalgebra.IsCocomm R B where
  comm_comp_comul := by
    apply LinearMap.ext; intro a; simp [Coalgebra.comul, comulB, yB, xB, xyB, TensorProduct.comm_tmul]; module

private lemma comulB_one : comulB 1 = 1 ⊗ₜ[R] 1 := by simp [comulB, BAlg_one]
private lemma comulB_y : comulB yB = yB ⊗ₜ[R] 1 + 1 ⊗ₜ[R] yB := by simp [comulB, yB]
private lemma comulB_x : comulB xB = xB ⊗ₜ[R] 1 + 1 ⊗ₜ[R] xB := by simp [comulB, xB]
private lemma comulB_xy : comulB xyB = xyB ⊗ₜ[R] 1 + xB ⊗ₜ[R] yB + yB ⊗ₜ[R] xB + 1 ⊗ₜ[R] xyB := by simp [comulB, xyB]

private lemma yB_mul_yB : yB * yB = (Polynomial.X : R) • xB := by
  apply BAlg.ext <;> simp [BAlg_smul, BAlg_mul, mulBAlg, yB, xB]
private lemma yB_mul_xB : yB * xB = xyB := by apply BAlg.ext <;> simp [BAlg_mul, mulBAlg, yB, xB, xyB]
private lemma xB_mul_yB : xB * yB = xyB := by rw [mul_comm, yB_mul_xB]
private lemma xB_mul_xB : xB * xB = 0 := by apply BAlg.ext <;> simp [BAlg_mul, BAlg_zero, mulBAlg, xB]
private lemma yB_mul_xyB : yB * xyB = 0 := by apply BAlg.ext <;> simp [BAlg_mul, BAlg_zero, mulBAlg, yB, xyB]
private lemma xyB_mul_yB : xyB * yB = 0 := by rw [mul_comm, yB_mul_xyB]
private lemma xB_mul_xyB : xB * xyB = 0 := by apply BAlg.ext <;> simp [BAlg_mul, BAlg_zero, mulBAlg, xB, xyB]
private lemma xyB_mul_xB : xyB * xB = 0 := by rw [mul_comm, xB_mul_xyB]
private lemma xyB_mul_xyB : xyB * xyB = 0 := by apply BAlg.ext <;> simp [BAlg_mul, BAlg_zero, mulBAlg, xyB]

private lemma comulB_mul_basis : ∀ u v : B,
    u = 1 ∨ u = yB ∨ u = xB ∨ u = xyB →
    v = 1 ∨ v = yB ∨ v = xB ∨ v = xyB →
    comulB (u * v) = comulB u * comulB v := by
  have h2t : ∀ z : B ⊗[R] B, z + z = 0 := fun z => by
    rw [← two_smul R z, two_R, zero_smul]
  have h2zs : ∀ z : B ⊗[R] B, (2 : ℤ) • z = 0 := fun z => by rw [two_zsmul, h2t]
  have h4zs : ∀ z : B ⊗[R] B, (4 : ℤ) • z = 0 := fun z => by
    rw [show (4 : ℤ) • z = (2 : ℤ) • ((2 : ℤ) • z) by abel, h2zs]
  intro u v hu hv
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
  all_goals
    simp only [one_mul, mul_one, yB_mul_yB, yB_mul_xB, xB_mul_yB, xB_mul_xB, yB_mul_xyB,
      xyB_mul_yB, xB_mul_xyB, xyB_mul_xB, xyB_mul_xyB, map_smul, map_zero,
      comulB_one, comulB_y, comulB_x, comulB_xy, mul_add, add_mul,
      Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.tmul_zero, TensorProduct.zero_tmul,
      TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_add, smul_zero, add_zero, zero_add]
  all_goals
    abel_nf
    try simp only [h2zs, h4zs, smul_zero, add_zero, zero_add]

private instance : Bialgebra R B := Bialgebra.mk' R B
  (by simp [Coalgebra.counit, counitB, BAlg_one])
  (fun {a b} => by dsimp [Coalgebra.counit, counitB]; simp [BAlg_mul, mulBAlg])
  (by simp [Coalgebra.comul, comulB, BAlg_one]; rfl)
  (fun {a b} => by
    change comulB (a * b) = comulB a * comulB b
    conv_lhs => rw [B_decomp a, B_decomp b]
    conv_rhs => rw [B_decomp a, B_decomp b]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_smul,
      comulB_mul_basis 1 1 (Or.inl rfl) (Or.inl rfl),
      comulB_mul_basis 1 yB (Or.inl rfl) (Or.inr (Or.inl rfl)),
      comulB_mul_basis 1 xB (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))),
      comulB_mul_basis 1 xyB (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))),
      comulB_mul_basis yB 1 (Or.inr (Or.inl rfl)) (Or.inl rfl),
      comulB_mul_basis yB yB (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)),
      comulB_mul_basis yB xB (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))),
      comulB_mul_basis yB xyB (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))),
      comulB_mul_basis xB 1 (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl),
      comulB_mul_basis xB yB (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)),
      comulB_mul_basis xB xB (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inl rfl))),
      comulB_mul_basis xB xyB (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))),
      comulB_mul_basis xyB 1 (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl),
      comulB_mul_basis xyB yB (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inl rfl)),
      comulB_mul_basis xyB xB (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))),
      comulB_mul_basis xyB xyB (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inr rfl)))])

private instance : HopfAlgebra R B where
  antipode := LinearMap.id
  mul_antipode_rTensor_comul := by
    apply LinearMap.ext; intro a
    simp only [LinearMap.comp_apply, Coalgebra.comul, comulB, Coalgebra.counit, counitB,
      LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, LinearMap.rTensor_tmul, LinearMap.id_apply,
      LinearMap.mul'_apply, Algebra.linearMap_apply, algebraMap_BAlg]
    apply BAlg.ext <;> simp [BAlg_add, BAlg_mul, BAlg_smul, BAlg_one, mulBAlg, yB, xB, xyB, add_self_R]
  mul_antipode_lTensor_comul := by
    apply LinearMap.ext; intro a
    simp only [LinearMap.comp_apply, Coalgebra.comul, comulB, Coalgebra.counit, counitB,
      LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, LinearMap.lTensor_tmul, LinearMap.id_apply,
      LinearMap.mul'_apply, Algebra.linearMap_apply, algebraMap_BAlg]
    apply BAlg.ext <;> simp [BAlg_add, BAlg_mul, BAlg_smul, BAlg_one, mulBAlg, yB, xB, xyB, add_self_R]

private lemma counit_graded : ∀ n > 0, ∀ a ∈ 𝒜 n, Coalgebra.counit (R := R) a = 0 := by
  intro n hn a ha
  rcases n with _ | _ | _ | _ | n
  · omega
  · exact ((mem_𝒜_1 a).mp ha).1
  · exact ((mem_𝒜_2 a).mp ha).1
  · exact ((mem_𝒜_3 a).mp ha).1
  · rw [(mem_𝒜_ge4 (by omega) a).mp ha]; rfl

private lemma antipode_graded : ∀ n, ∀ a ∈ 𝒜 n, HopfAlgebra.antipode (R := R) a ∈ 𝒜 n :=
  fun _ _ ha => ha

private lemma comul_graded : ∀ n, ∀ a ∈ 𝒜 n, Coalgebra.comul (R := R) a ∈
    ⨆ p : Fin (n + 1), LinearMap.range (TensorProduct.map (𝒜 p.1).subtype (𝒜 (n - p.1)).subtype) := by
  have htmul : ∀ (n : ℕ) (p : Fin (n + 1)) (u v : B), u ∈ 𝒜 p.1 → v ∈ 𝒜 (n - p.1) →
      u ⊗ₜ[R] v ∈ ⨆ q : Fin (n + 1),
        LinearMap.range (TensorProduct.map (𝒜 q.1).subtype (𝒜 (n - q.1)).subtype) :=
    fun n p u v hu hv => Submodule.mem_iSup_of_mem p ⟨⟨u, hu⟩ ⊗ₜ[R] ⟨v, hv⟩, rfl⟩
  have h1 : (1 : B) ∈ 𝒜 0 := ⟨rfl, rfl, rfl⟩
  have hy : yB ∈ 𝒜 1 := ⟨rfl, rfl, rfl⟩
  have hx : xB ∈ 𝒜 2 := ⟨rfl, rfl, rfl⟩
  have hxy : xyB ∈ 𝒜 3 := ⟨rfl, rfl, rfl⟩
  intro n a ha
  rcases n with _ | _ | _ | _ | n
  · rw [mem_𝒜_0] at ha
    change comulB a ∈ _
    simp only [comulB, LinearMap.coe_mk, AddHom.coe_mk, ha.1, ha.2.1, ha.2.2, zero_smul, add_zero]
    exact Submodule.smul_mem _ _ (htmul 0 0 1 1 h1 h1)
  · rw [mem_𝒜_1] at ha
    change comulB a ∈ _
    simp only [comulB, LinearMap.coe_mk, AddHom.coe_mk, ha.1, ha.2.1, ha.2.2, zero_smul, add_zero, zero_add]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (htmul 1 ⟨1, by omega⟩ yB 1 hy h1) (htmul 1 ⟨0, by omega⟩ 1 yB h1 hy))
  · rw [mem_𝒜_2] at ha
    change comulB a ∈ _
    simp only [comulB, LinearMap.coe_mk, AddHom.coe_mk, ha.1, ha.2.1, ha.2.2, zero_smul, add_zero, zero_add]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (htmul 2 ⟨2, by omega⟩ xB 1 hx h1) (htmul 2 ⟨0, by omega⟩ 1 xB h1 hx))
  · rw [mem_𝒜_3] at ha
    change comulB a ∈ _
    simp only [comulB, LinearMap.coe_mk, AddHom.coe_mk, ha.1, ha.2.1, ha.2.2, zero_smul, add_zero, zero_add]
    exact Submodule.smul_mem _ _
      (Submodule.add_mem _
        (Submodule.add_mem _
          (Submodule.add_mem _ (htmul 3 ⟨3, by omega⟩ xyB 1 hxy h1) (htmul 3 ⟨2, by omega⟩ xB yB hx hy))
          (htmul 3 ⟨1, by omega⟩ yB xB hy hx))
        (htmul 3 ⟨0, by omega⟩ 1 xyB h1 hxy))
  · rw [(mem_𝒜_ge4 (by omega) a).mp ha, map_zero]; exact Submodule.zero_mem _

private def redB (t : k) : B →+* BFin t where
  toFun a := ⟨a.c0.eval t, a.c1.eval t, a.c2.eval t, a.c3.eval t⟩
  map_one' := by apply BAlg.ext <;> simp [BAlg_one]
  map_mul' _ _ := by apply BAlg.ext <;> simp [BAlg_mul, mulBAlg]
  map_zero' := by apply BAlg.ext <;> simp [BAlg_zero]
  map_add' _ _ := by apply BAlg.ext <;> simp [BAlg_add]

private lemma redB_algebraMap (t : k) (r : R) :
    redB t (algebraMap R B r) = algebraMap k (BFin t) (r.eval t) := by
  rw [algebraMap_BAlg, algebraMap_BAlg]; simp [redB]

private lemma spec0_B_no_single_gen : ¬ ∃ g : B, Algebra.adjoin R {g} = ⊤ := by
  rintro ⟨g, hg⟩; let g0 := redB 0 g
  have hsub : ∀ b : B, redB 0 b ∈ Submodule.span k {(1 : BFin 0), g0} := fun b => by
    have hb : b ∈ Algebra.adjoin R {g} := hg ▸ Algebra.mem_top
    induction hb using Algebra.adjoin_induction with
    | mem _ hx => rw [Set.mem_singleton_iff.mp hx]; exact Submodule.subset_span (by simp [g0])
    | algebraMap r => rw [redB_algebraMap, Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | mul _ _ _ _ hx hy =>
      rw [map_mul]
      refine Submodule.span_induction (fun u hu => ?_) (by simp) (fun _ _ _ _ ha hb => by rw [add_mul]; exact Submodule.add_mem _ ha hb)
        (fun _ _ _ ha => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha) hx
      refine Submodule.span_induction (fun v hv => ?_) (by simp) (fun _ _ _ _ ha hb => by rw [mul_add]; exact Submodule.add_mem _ ha hb)
        (fun _ _ _ ha => by rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha) hy
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · simpa using Submodule.subset_span (by simp : (1 : BFin 0) ∈ _)
      · simpa using Submodule.subset_span (by simp : g0 ∈ _)
      · simpa using Submodule.subset_span (by simp : g0 ∈ _)
      · have hg2 : g0 * g0 = algebraMap k (BFin 0) (g0.c0 ^ 2) := by
          apply BAlg.ext <;> simp [BAlg_mul, mulBAlg, algebraMap_BAlg, sq] <;> ring_nf <;> simp [CharTwo.two_eq_zero]
        rw [hg2, Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have htop : Submodule.span k {(1 : BFin 0), g0} = ⊤ := eq_top_iff.mpr fun z _ => by
    rw [show z = redB 0 ⟨Polynomial.C z.c0, Polynomial.C z.c1, Polynomial.C z.c2, Polynomial.C z.c3⟩ by apply BAlg.ext <;> simp [redB]]
    exact hsub _
  have h1 : Module.finrank k (BFin 0) = 4 := by rw [(eBAlg (S := k) (t := 0)).finrank_eq, Module.finrank_fin_fun]
  have h2 : Module.finrank k (BFin 0) ≤ 2 := by
    rw [← finrank_top k (BFin 0), ← htop]; exact (_root_.finrank_span_le_card _).trans (by simp [Finset.card_le_two])
  omega

private def specIdeal (c : k) (M : Type) [CommRing M] [Algebra R M] : Ideal M :=
  Ideal.span ({algebraMap R M (Polynomial.X - Polynomial.C c)} : Set M)

private abbrev SpecAt (c : k) (M : Type) [CommRing M] [Algebra R M] : Type := M ⧸ specIdeal c M

private instance (c : k) (M : Type) [CommRing M] [Algebra R M] : Algebra k (SpecAt c M) :=
  Algebra.compHom (SpecAt c M) ((algebraMap R (SpecAt c M)).comp (Polynomial.C : k →+* R))

private instance (c : k) (M : Type) [CommRing M] [Algebra R M] : IsScalarTower k R (SpecAt c M) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

private lemma specAt_algebraMap_eq (c : k) (M : Type) [CommRing M] [Algebra R M] (p : R) :
    algebraMap R (SpecAt c M) p = algebraMap k (SpecAt c M) (p.eval c) := by
  have hdvd : (Polynomial.X - Polynomial.C c) ∣ (p - Polynomial.C (p.eval c)) :=
    Polynomial.dvd_iff_isRoot.mpr (by simp)
  rcases hdvd with ⟨q, hq⟩
  have hz : algebraMap R (SpecAt c M) (Polynomial.X - Polynomial.C c) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [← sub_eq_zero]
  change algebraMap R (SpecAt c M) p - algebraMap R (SpecAt c M) (Polynomial.C (p.eval c)) = 0
  rw [← map_sub, hq, map_mul, hz, zero_mul]

private def specTensor (c : k) (M N : Type) [CommRing M] [Algebra R M] [CommRing N] [Algebra R N] :
    SpecAt c (M ⊗[R] N) ≃ₐ[k] SpecAt c M ⊗[k] SpecAt c N := by
  let qM := Ideal.Quotient.mkₐ R (specIdeal c M)
  let qN := Ideal.Quotient.mkₐ R (specIdeal c N)
  let qMN := Ideal.Quotient.mkₐ R (specIdeal c (M ⊗[R] N))
  let fwdM : M →ₐ[R] SpecAt c M ⊗[k] SpecAt c N :=
    (Algebra.TensorProduct.includeLeft (R := k) (S := R) (A := SpecAt c M) (B := SpecAt c N)).comp qM
  let fwdN : N →ₐ[R] SpecAt c M ⊗[k] SpecAt c N :=
    { toRingHom := (Algebra.TensorProduct.includeRight (R := k) (A := SpecAt c M) (B := SpecAt c N)).toRingHom.comp qN.toRingHom
      commutes' := fun p => by
        change (1 : SpecAt c M) ⊗ₜ[k] algebraMap R (SpecAt c N) p =
          algebraMap R (SpecAt c M) p ⊗ₜ[k] (1 : SpecAt c N)
        rw [specAt_algebraMap_eq, specAt_algebraMap_eq, Algebra.algebraMap_eq_smul_one,
          Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul] }
  let fwd0 : (M ⊗[R] N) →ₐ[R] SpecAt c M ⊗[k] SpecAt c N :=
    Algebra.TensorProduct.lift fwdM fwdN fun _ _ => Commute.all _ _
  let fwd : SpecAt c (M ⊗[R] N) →ₐ[k] SpecAt c M ⊗[k] SpecAt c N :=
    { toRingHom := Ideal.Quotient.lift _ fwd0.toRingHom fun x hx => by
        rw [specIdeal, Ideal.mem_span_singleton] at hx; rcases hx with ⟨w, rfl⟩
        have h0 : fwd0 (algebraMap R (M ⊗[R] N) (Polynomial.X - Polynomial.C c)) = 0 := by
          rw [AlgHom.commutes]
          have hz : algebraMap R (SpecAt c M) (Polynomial.X - Polynomial.C c) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
          change algebraMap R (SpecAt c M) (Polynomial.X - Polynomial.C c) ⊗ₜ[k] (1 : SpecAt c N) = 0
          rw [hz, TensorProduct.zero_tmul]
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, h0, zero_mul]
      commutes' := fun a => by
        change fwd0 (algebraMap R (M ⊗[R] N) (Polynomial.C a)) = algebraMap k (SpecAt c M ⊗[k] SpecAt c N) a
        rw [AlgHom.commutes]; rfl }
  let bwdM : SpecAt c M →ₐ[k] SpecAt c (M ⊗[R] N) :=
    (Ideal.Quotient.liftₐ _ (qMN.comp Algebra.TensorProduct.includeLeft) fun m hm => by
      rw [specIdeal, Ideal.mem_span_singleton] at hm; rcases hm with ⟨w, rfl⟩
      simp only [AlgHom.coe_comp, Function.comp_apply, map_mul, AlgHom.commutes]
      have hz : algebraMap R (SpecAt c (M ⊗[R] N)) (Polynomial.X - Polynomial.C c) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [hz, zero_mul]).restrictScalars k
  let bwdN : SpecAt c N →ₐ[k] SpecAt c (M ⊗[R] N) :=
    (Ideal.Quotient.liftₐ _ (qMN.comp Algebra.TensorProduct.includeRight) fun n hn => by
      rw [specIdeal, Ideal.mem_span_singleton] at hn; rcases hn with ⟨w, rfl⟩
      simp only [AlgHom.coe_comp, Function.comp_apply, map_mul, AlgHom.commutes]
      have hz : algebraMap R (SpecAt c (M ⊗[R] N)) (Polynomial.X - Polynomial.C c) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [hz, zero_mul]).restrictScalars k
  let bwd : SpecAt c M ⊗[k] SpecAt c N →ₐ[k] SpecAt c (M ⊗[R] N) :=
    Algebra.TensorProduct.lift bwdM bwdN fun _ _ => Commute.all _ _
  have hfwd_mk : ∀ t : M ⊗[R] N, fwd (Ideal.Quotient.mk _ t) = fwd0 t := fun _ => rfl
  have hbwd_tmul : ∀ (m : M) (n : N),
      bwd (Ideal.Quotient.mk _ m ⊗ₜ[k] Ideal.Quotient.mk _ n) = Ideal.Quotient.mk _ (m ⊗ₜ[R] n) := fun m n => by
    change bwdM (Ideal.Quotient.mk _ m) * bwdN (Ideal.Quotient.mk _ n) = Ideal.Quotient.mk _ (m ⊗ₜ[R] n)
    change Ideal.Quotient.mk _ (m ⊗ₜ[R] (1 : N)) * Ideal.Quotient.mk _ ((1 : M) ⊗ₜ[R] n) = Ideal.Quotient.mk _ (m ⊗ₜ[R] n)
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hfwd0_tmul : ∀ (m : M) (n : N),
      fwd0 (m ⊗ₜ[R] n) = Ideal.Quotient.mk _ m ⊗ₜ[k] Ideal.Quotient.mk _ n := fun m n => by
    change fwdM m * fwdN n = Ideal.Quotient.mk _ m ⊗ₜ[k] Ideal.Quotient.mk _ n
    change (Ideal.Quotient.mk _ m ⊗ₜ[k] (1 : SpecAt c N)) * ((1 : SpecAt c M) ⊗ₜ[k] Ideal.Quotient.mk _ n) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply Algebra.TensorProduct.ext' fun x y => ?_
    obtain ⟨m, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨n, rfl⟩ := Ideal.Quotient.mk_surjective y
    simp only [AlgHom.comp_apply, AlgHom.id_apply, hbwd_tmul, hfwd_mk, hfwd0_tmul]
  · apply AlgHom.ext fun z => ?_
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul m n =>
      simp only [AlgHom.comp_apply, AlgHom.id_apply, hfwd_mk, hfwd0_tmul, hbwd_tmul]
    | add x y hx hy =>
      simp only [AlgHom.comp_apply, AlgHom.id_apply] at hx hy ⊢
      rw [map_add, map_add, map_add, hx, hy]

private def specAtEquiv (c : k) {M₁ M₂ : Type} [CommRing M₁] [Algebra R M₁]
    [CommRing M₂] [Algebra R M₂] (e : M₁ ≃ₐ[R] M₂) : SpecAt c M₁ ≃ₐ[k] SpecAt c M₂ := by
  let q1 := Ideal.Quotient.mkₐ R (specIdeal c M₁); let q2 := Ideal.Quotient.mkₐ R (specIdeal c M₂)
  let f : SpecAt c M₁ →ₐ[k] SpecAt c M₂ :=
    (Ideal.Quotient.liftₐ _ (q2.comp e.toAlgHom) fun x hx => by
      rw [specIdeal, Ideal.mem_span_singleton] at hx; rcases hx with ⟨w, rfl⟩
      simp only [AlgHom.coe_comp, Function.comp_apply, map_mul, AlgHom.commutes]
      have hz : algebraMap R (SpecAt c M₂) (Polynomial.X - Polynomial.C c) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [hz, zero_mul]).restrictScalars k
  let g : SpecAt c M₂ →ₐ[k] SpecAt c M₁ :=
    (Ideal.Quotient.liftₐ _ (q1.comp e.symm.toAlgHom) fun x hx => by
      rw [specIdeal, Ideal.mem_span_singleton] at hx; rcases hx with ⟨w, rfl⟩
      simp only [AlgHom.coe_comp, Function.comp_apply, map_mul, AlgHom.commutes]
      have hz : algebraMap R (SpecAt c M₁) (Polynomial.X - Polynomial.C c) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [hz, zero_mul]).restrictScalars k
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply AlgHom.ext fun z => ?_
    obtain ⟨m, rfl⟩ := Ideal.Quotient.mk_surjective z
    change f (g (Ideal.Quotient.mk _ m)) = Ideal.Quotient.mk _ m
    have hg : g (Ideal.Quotient.mk _ m) = Ideal.Quotient.mk _ (e.symm m) := rfl
    rw [hg]; change Ideal.Quotient.mk _ (e (e.symm m)) = Ideal.Quotient.mk _ m; simp
  · apply AlgHom.ext fun z => ?_
    obtain ⟨m, rfl⟩ := Ideal.Quotient.mk_surjective z
    change g (f (Ideal.Quotient.mk _ m)) = Ideal.Quotient.mk _ m
    have hf : f (Ideal.Quotient.mk _ m) = Ideal.Quotient.mk _ (e m) := rfl
    rw [hf]; change Ideal.Quotient.mk _ (e.symm (e m)) = Ideal.Quotient.mk _ m; simp

private def spec1EquivB : SpecAt 1 B ≃ₐ[k] BFin 1 := by
  let q := Ideal.Quotient.mk (specIdeal 1 B)
  let fwd : SpecAt 1 B →ₐ[k] BFin 1 :=
    { toRingHom := Ideal.Quotient.lift _ (redB 1) fun x hx => by
        rw [specIdeal, Ideal.mem_span_singleton] at hx; rcases hx with ⟨w, rfl⟩; simp [map_mul, redB_algebraMap]
      commutes' := fun c => by change (redB 1) (algebraMap R B (Polynomial.C c)) = algebraMap k (BFin 1) c; rw [redB_algebraMap]; simp }
  let bwd : BFin 1 →ₐ[k] SpecAt 1 B :=
    { toFun := fun v => q ⟨Polynomial.C v.c0, Polynomial.C v.c1, Polynomial.C v.c2, Polynomial.C v.c3⟩
      map_one' := by simp [BAlg_one]; rfl
      map_mul' := fun a b => by
        rw [← map_mul, ← sub_eq_zero, ← map_sub]
        have heq : (⟨Polynomial.C (a * b).c0, Polynomial.C (a * b).c1, Polynomial.C (a * b).c2, Polynomial.C (a * b).c3⟩ : B) -
            ⟨Polynomial.C a.c0, Polynomial.C a.c1, Polynomial.C a.c2, Polynomial.C a.c3⟩ *
            ⟨Polynomial.C b.c0, Polynomial.C b.c1, Polynomial.C b.c2, Polynomial.C b.c3⟩ =
            algebraMap R B (Polynomial.X - Polynomial.C 1) * ⟨0, 0, -(Polynomial.C a.c1 * Polynomial.C b.c1), 0⟩ := by
          rw [algebraMap_BAlg]; apply BAlg.ext <;> simp [BAlg_sub, BAlg_mul, mulBAlg]; ring
        change q _ = 0; rw [heq, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      map_zero' := by simp [BAlg_zero]; rfl
      map_add' := fun a b => by rw [← map_add]; congr 1; apply BAlg.ext <;> simp [BAlg_add]
      commutes' := fun c => by
        simp only [algebraMap_BAlg, map_zero]
        change q (algebraMap R B (Polynomial.C c)) = algebraMap k (SpecAt 1 B) c
        rfl }
  refine AlgEquiv.ofAlgHom fwd bwd (AlgHom.ext fun v => by apply BAlg.ext <;> simp [fwd, bwd, q, redB])
    (AlgHom.ext fun z => by
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hdvd : ∀ p : R, ∃ q0 : R, p - Polynomial.C (p.eval 1) = (Polynomial.X - Polynomial.C 1) * q0 := fun p =>
        Polynomial.dvd_iff_isRoot.mpr (by simp)
      obtain ⟨q0, h0⟩ := hdvd b.c0; obtain ⟨q1, h1⟩ := hdvd b.c1
      obtain ⟨q2, h2⟩ := hdvd b.c2; obtain ⟨q3, h3⟩ := hdvd b.c3
      change bwd (fwd (q b)) = q b; rw [← sub_eq_zero]; change q _ - q b = 0; rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      have heq : (⟨Polynomial.C (b.c0.eval 1), Polynomial.C (b.c1.eval 1),
          Polynomial.C (b.c2.eval 1), Polynomial.C (b.c3.eval 1)⟩ : B) - b =
          algebraMap R B (Polynomial.X - Polynomial.C 1) * ⟨-q0, -q1, -q2, -q3⟩ := by
        rw [algebraMap_BAlg]; apply BAlg.ext <;> simp only [BAlg_sub, BAlg_mul, mulBAlg,
          zero_mul, mul_zero, add_zero]
        · rw [mul_neg, ← h0]; ring
        · rw [mul_neg, ← h1]; ring
        · rw [mul_neg, ← h2]; ring
        · rw [mul_neg, ← h3]; ring
      change (⟨Polynomial.C (b.c0.eval 1), Polynomial.C (b.c1.eval 1),
          Polynomial.C (b.c2.eval 1), Polynomial.C (b.c3.eval 1)⟩ : B) - b ∈ specIdeal 1 B
      rw [heq]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))

private lemma bfin1_sq (z : BFin 1) : z ^ 2 = ⟨z.c0 * z.c0, 0, z.c1 * z.c1, 0⟩ := by
  apply BAlg.ext <;> simp [sq, BAlg_mul, mulBAlg]
  · rw [mul_comm z.c1 z.c0, add_self_k]
  · rw [mul_comm z.c2 z.c0, add_self_k]
  · rw [mul_comm z.c3 z.c0, add_self_k, zero_add, mul_comm z.c2 z.c1, add_self_k]

private lemma bfin1_sq_zero_card : (Finset.univ.filter fun z : BFin 1 => z ^ 2 = 0).card = 4 := by
  have hmem : ∀ z : BFin 1, z ^ 2 = 0 ↔ z.c0 = 0 ∧ z.c1 = 0 := fun z => by
    rw [bfin1_sq]
    constructor
    · intro h
      exact ⟨mul_self_eq_zero.mp (congrArg BAlg.c0 h), mul_self_eq_zero.mp (congrArg BAlg.c2 h)⟩
    · rintro ⟨h0, h1⟩; apply BAlg.ext <;> simp [BAlg_zero, h0, h1]
  have heq : (Finset.univ.filter fun z : BFin 1 => z ^ 2 = 0) =
      Finset.map ⟨fun p : k × k => (⟨0, 0, p.1, p.2⟩ : BFin 1), fun a b h => by
        have h1 : a.1 = b.1 := congrArg BAlg.c2 h
        have h2 : a.2 = b.2 := congrArg BAlg.c3 h
        exact Prod.ext h1 h2⟩ Finset.univ := by
    ext z; simp [hmem z]
    exact ⟨fun ⟨h0, h1⟩ => ⟨z.c2, z.c3, BAlg.ext h0.symm h1.symm rfl rfl⟩, fun ⟨_, _, hz⟩ => by rw [← hz]; exact ⟨rfl, rfl⟩⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_prod, ZMod.card]

private lemma bfin1_pow4_trichotomy (z : BFin 1) : z ^ 4 = 0 ∨ z ^ 4 = 1 := by
  have hz4 : z ^ 4 = ⟨(z.c0 * z.c0) * (z.c0 * z.c0), 0, 0, 0⟩ := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, bfin1_sq]
    apply BAlg.ext <;> simp [BAlg_mul, mulBAlg]
    rw [mul_comm (z.c1 * z.c1) (z.c0 * z.c0), add_self_k]
  have hc0 : z.c0 = 0 ∨ z.c0 = 1 := by
    generalize z.c0 = x; fin_cases x <;> [left; right] <;> rfl
  rcases hc0 with h0 | h0
  · left; rw [hz4, h0]; apply BAlg.ext <;> simp [BAlg_zero]
  · right; rw [hz4, h0]; apply BAlg.ext <;> simp [BAlg_one]

open Classical in
private lemma split_t1_trivial (M N : Type) [CommRing M] [Algebra R M] [CommRing N] [Algebra R N]
    (e : B ≃ₐ[R] M ⊗[R] N) (εM : M →ₐ[R] R) (εN : N →ₐ[R] R) :
    (∀ m : M, εM m = 0 → m ∈ specIdeal 1 M) ∨ (∀ n : N, εN n = 0 → n ∈ specIdeal 1 N) := by
  let e1 : SpecAt 1 M ⊗[k] SpecAt 1 N ≃ₐ[k] BFin 1 :=
    (specTensor 1 M N).symm.trans ((specAtEquiv 1 e.symm).trans spec1EquivB)
  let ev1 : R →+* k := Polynomial.evalRingHom 1
  let ε₁M : SpecAt 1 M →ₐ[k] k :=
    { toRingHom := Ideal.Quotient.lift _ (ev1.comp εM.toRingHom) fun x hx => by
        rw [specIdeal, Ideal.mem_span_singleton] at hx; rcases hx with ⟨w, rfl⟩; simp [map_mul, ev1]
      commutes' := fun c => by change ev1 (εM (algebraMap R M (Polynomial.C c))) = c; simp [ev1] }
  let ε₁N : SpecAt 1 N →ₐ[k] k :=
    { toRingHom := Ideal.Quotient.lift _ (ev1.comp εN.toRingHom) fun x hx => by
        rw [specIdeal, Ideal.mem_span_singleton] at hx; rcases hx with ⟨w, rfl⟩; simp [map_mul, ev1]
      commutes' := fun c => by change ev1 (εN (algebraMap R N (Polynomial.C c))) = c; simp [ev1] }
  by_contra hboth; push Not at hboth
  rcases hboth with ⟨⟨m, hm0, hm_not⟩, ⟨n, hn0, hn_not⟩⟩
  let u : SpecAt 1 M := Ideal.Quotient.mk _ m; let v : SpecAt 1 N := Ideal.Quotient.mk _ n
  have hu0 : ε₁M u = 0 := by change (εM m).eval 1 = 0; rw [hm0]; simp
  have hv0 : ε₁N v = 0 := by change (εN n).eval 1 = 0; rw [hn0]; simp
  have hu_ne : u ≠ 0 := fun h => hm_not (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hv_ne : v ≠ 0 := fun h => hn_not (Ideal.Quotient.eq_zero_iff_mem.mp h)
  let pL : SpecAt 1 M ⊗[k] SpecAt 1 N →ₐ[k] SpecAt 1 M :=
    (Algebra.TensorProduct.rid k k (SpecAt 1 M)).toAlgHom.comp (Algebra.TensorProduct.map (.id k _) ε₁N)
  let pR : SpecAt 1 M ⊗[k] SpecAt 1 N →ₐ[k] SpecAt 1 N :=
    (Algebra.TensorProduct.lid k (SpecAt 1 N)).toAlgHom.comp (Algebra.TensorProduct.map ε₁M (.id k _))
  have hpL_tmul : ∀ (x : SpecAt 1 M) (y : SpecAt 1 N), pL (x ⊗ₜ[k] y) = (ε₁N y) • x := fun x y => by
    simp only [pL, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    exact Algebra.TensorProduct.rid_tmul k (ε₁N y) x
  have hpR_tmul : ∀ (x : SpecAt 1 M) (y : SpecAt 1 N), pR (x ⊗ₜ[k] y) = (ε₁M x) • y := fun x y => by
    simp only [pR, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    exact Algebra.TensorProduct.lid_tmul (ε₁M x) y
  have hu4 : u ^ 4 = 0 := by
    rcases bfin1_pow4_trichotomy (e1 (u ⊗ₜ[k] 1)) with h | h
    · have h1 := congrArg pL (e1.injective (by rw [map_pow, h, map_zero] : e1 ((u ⊗ₜ[k] (1 : SpecAt 1 N)) ^ 4) = e1 0))
      rw [map_pow, hpL_tmul, map_one, one_smul, map_zero] at h1; exact h1
    · have h1 := congrArg ε₁M (congrArg pL (e1.injective (by rw [map_pow, h, map_one] : e1 ((u ⊗ₜ[k] (1 : SpecAt 1 N)) ^ 4) = e1 1)))
      rw [map_pow, hpL_tmul, map_one, one_smul, map_pow, hu0, zero_pow (by norm_num), map_one, map_one] at h1
      exact absurd h1 zero_ne_one
  have hv4 : v ^ 4 = 0 := by
    rcases bfin1_pow4_trichotomy (e1 ((1 : SpecAt 1 M) ⊗ₜ[k] v)) with h | h
    · have h1 := congrArg pR (e1.injective (by rw [map_pow, h, map_zero] : e1 (((1 : SpecAt 1 M) ⊗ₜ[k] v) ^ 4) = e1 0))
      rw [map_pow, hpR_tmul, map_one, one_smul, map_zero] at h1; exact h1
    · have h1 := congrArg ε₁N (congrArg pR (e1.injective (by rw [map_pow, h, map_one] : e1 (((1 : SpecAt 1 M) ⊗ₜ[k] v) ^ 4) = e1 1)))
      rw [map_pow, hpR_tmul, map_one, one_smul, map_pow, hv0, zero_pow (by norm_num), map_one, map_one] at h1
      exact absurd h1 zero_ne_one
  let pick {T : Type} [CommRing T] [Algebra k T] (x : T) (hx0 : x ≠ 0) (hx4 : x ^ 4 = 0)
      (ε : T →ₐ[k] k) (hε : ε x = 0) : {y : T // y ≠ 0 ∧ y ^ 2 = 0 ∧ ε y = 0} :=
    if h2 : x ^ 2 = 0 then ⟨x, hx0, h2, hε⟩
    else if h3 : x ^ 3 = 0 then ⟨x ^ 2, h2, by rw [← pow_mul, show 2 * 2 = 4 by rfl, hx4], by simp [hε]⟩
    else ⟨x ^ 3, h3, by rw [← pow_mul]; calc x ^ 6 = x ^ 4 * x ^ 2 := by ring
      _ = 0 := by rw [hx4, zero_mul], by simp [hε]⟩
  obtain ⟨u₀, hu₀_ne, hu₀_sq, hu₀_ε⟩ := pick u hu_ne hu4 ε₁M hu0
  obtain ⟨v₀, hv₀_ne, hv₀_sq, hv₀_ε⟩ := pick v hv_ne hv4 ε₁N hv0
  let φ : k × k × k → BFin 1 := fun ⟨a, b, c⟩ =>
    e1 (a • (u₀ ⊗ₜ[k] 1) + b • ((1 : SpecAt 1 M) ⊗ₜ[k] v₀) + c • (u₀ ⊗ₜ[k] v₀))
  have smul_inj : ∀ {V : Type} [AddCommGroup V] [Module k V] {x : V}, x ≠ 0 →
      ∀ {a b : k}, a • x = b • x → a = b := fun {V} _ _ {x} hx {a b} hab => by
    have hsub : (a - b) • x = 0 := by rw [sub_smul, hab, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hx)
  have hinj : Function.Injective φ := fun ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h => by
    have h' := e1.injective h
    have ha : a₁ • u₀ = a₂ • u₀ := by
      have h1 := congrArg pL h'
      simp only [map_add, map_smul, hpL_tmul, map_one, one_smul, hv₀_ε, zero_smul, smul_zero, add_zero] at h1
      exact h1
    have hb : b₁ • v₀ = b₂ • v₀ := by
      have h1 := congrArg pR h'
      simp only [map_add, map_smul, hpR_tmul, map_one, one_smul, hu₀_ε, zero_smul, smul_zero, add_zero, zero_add] at h1
      exact h1
    have ha' : a₁ = a₂ := smul_inj hu₀_ne ha
    have hb' : b₁ = b₂ := smul_inj hv₀_ne hb
    subst ha'; subst hb'
    have hc : c₁ • (u₀ ⊗ₜ[k] v₀) = c₂ • (u₀ ⊗ₜ[k] v₀) :=
      add_left_cancel (a := a₁ • (u₀ ⊗ₜ[k] 1) + b₁ • ((1 : SpecAt 1 M) ⊗ₜ[k] v₀)) h'
    have huv : u₀ ⊗ₜ[k] v₀ ≠ 0 := fun h0 => by
      let bM := Module.Free.chooseBasis k (SpecAt 1 M); let bN := Module.Free.chooseBasis k (SpecAt 1 N)
      have hM : ∃ i, bM.repr u₀ i ≠ 0 := by
        by_contra hn; push Not at hn
        exact hu₀_ne (bM.repr.injective (Finsupp.ext fun i => by simpa using hn i))
      have hN : ∃ j, bN.repr v₀ j ≠ 0 := by
        by_contra hn; push Not at hn
        exact hv₀_ne (bN.repr.injective (Finsupp.ext fun j => by simpa using hn j))
      rcases hM with ⟨i, hi⟩; rcases hN with ⟨j, hj⟩
      let ψ : SpecAt 1 M ⊗[k] SpecAt 1 N →ₗ[k] k :=
        (LinearMap.mul' k k).comp (TensorProduct.map (bM.coord i) (bN.coord j))
      have hψ := congrArg ψ h0
      simp only [ψ, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply, map_zero,
        Module.Basis.coord_apply] at hψ
      exact (mul_ne_zero hi hj) hψ
    have hc' : c₁ = c₂ := smul_inj huv hc
    subst hc'; rfl
  have hsq0 : ∀ t : k × k × k, (φ t) ^ 2 = 0 := fun ⟨a, b, c⟩ => by
    rw [← map_pow]; convert map_zero e1 using 2
    have h2 : ∀ z : SpecAt 1 M ⊗[k] SpecAt 1 N, z + z = 0 := fun z => by
      rw [← two_smul k z, show (2 : k) = 0 from CharTwo.two_eq_zero, zero_smul]
    have hsq_add : ∀ x y : SpecAt 1 M ⊗[k] SpecAt 1 N, (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
      calc (x + y) ^ 2 = x ^ 2 + (x * y + x * y) + y ^ 2 := by ring
        _ = x ^ 2 + y ^ 2 := by rw [h2 _, add_zero]
    rw [hsq_add, hsq_add]
    have hs1 : (a • (u₀ ⊗ₜ[k] (1 : SpecAt 1 N))) ^ 2 = 0 := by
      rw [smul_pow, Algebra.TensorProduct.tmul_pow, hu₀_sq, TensorProduct.zero_tmul, smul_zero]
    have hs2 : (b • ((1 : SpecAt 1 M) ⊗ₜ[k] v₀)) ^ 2 = 0 := by
      rw [smul_pow, Algebra.TensorProduct.tmul_pow, hv₀_sq, TensorProduct.tmul_zero, smul_zero]
    have hs3 : (c • (u₀ ⊗ₜ[k] v₀)) ^ 2 = 0 := by
      rw [smul_pow, Algebra.TensorProduct.tmul_pow, hu₀_sq, TensorProduct.zero_tmul, smul_zero]
    rw [hs1, hs2, hs3, add_zero, add_zero]
  have hsub : Finset.univ.image φ ⊆ Finset.univ.filter fun z : BFin 1 => z ^ 2 = 0 := fun z hz => by
    rcases Finset.mem_image.mp hz with ⟨t, _, rfl⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsq0 t⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, bfin1_sq_zero_card, Finset.card_univ, Fintype.card_prod,
    Fintype.card_prod, ZMod.card] at hcard; norm_num at hcard

private lemma descent_factor {C : Type} [CommRing C] [Algebra R C] (ι : C →ₐ[R] B) (hι : Function.Injective ι)
    (ε : C →ₐ[R] R) (hspec : ∀ c : C, ε c = 0 → c ∈ specIdeal 1 C) : Nonempty (C ≃ₐ[R] R) := by
  have hpow : ∀ m : ℕ, ∀ c : C, ε c = 0 → ∃ c' : C, ε c' = 0 ∧ c = (Polynomial.X - Polynomial.C (1 : k)) ^ m • c' := by
    intro m; induction m with
    | zero => intro c hc; exact ⟨c, hc, by simp⟩
    | succ m ih =>
      intro c hc; obtain ⟨c₁, hc₁, rfl⟩ := ih c hc
      have hmem := hspec c₁ hc₁; rw [specIdeal, Ideal.mem_span_singleton] at hmem; rcases hmem with ⟨c', hc'⟩
      have hε' : ε c' = 0 := by
        have hmul : (Polynomial.X - Polynomial.C (1 : k)) * ε c' = 0 := by
          have := congrArg ε hc'; rw [hc₁, map_mul, AlgHom.commutes] at this; exact this.symm
        exact (mul_eq_zero.mp hmul).resolve_left (Polynomial.X_sub_C_ne_zero 1)
      exact ⟨c', hε', by rw [hc', ← Algebra.smul_def, smul_smul, ← pow_succ]⟩
  have hker : ∀ c : C, ε c = 0 → c = 0 := fun c hc => by
    by_contra hne
    have heB : eBAlg (ι c) ≠ 0 := fun h => by
      have h0 : ι c = 0 := eBAlg.injective (by simpa using h)
      exact hne (hι (h0.trans (map_zero ι).symm))
    obtain ⟨j, hj⟩ := Function.ne_iff.mp heB
    obtain ⟨c', _, hc'⟩ := hpow ((eBAlg (ι c) j).natDegree + 1) c hc
    have hdvd : (Polynomial.X - Polynomial.C (1 : k)) ^ ((eBAlg (ι c) j).natDegree + 1) ∣ eBAlg (ι c) j :=
      ⟨eBAlg (ι c') j, by
        have h1 := congrArg (fun z => (eBAlg (S := R) (t := Polynomial.X) (ι z)) j) hc'
        rwa [map_smul, map_smul, Pi.smul_apply, smul_eq_mul] at h1⟩
    have hle := Polynomial.natDegree_le_of_dvd hdvd hj
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at hle; omega
  refine ⟨AlgEquiv.ofAlgHom ε (Algebra.ofId R C) (AlgHom.ext fun r => by simp) (AlgHom.ext fun c => ?_)⟩
  exact (sub_eq_zero.mp (hker (c - algebraMap R C (ε c)) (by simp))).symm

private def tensorCounit : ∀ (p : ℕ) (G : Fin p → Type) [∀ i, Ring (G i)] [∀ i, HopfAlgebra R (G i)],
    OMA.S_mo_123053.TensorProdList R p G →ₐ[R] R
  | 0, _, _, _ =>
      { toFun := id, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
        map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  | p + 1, G, _, _ =>
      let eStep : OMA.S_mo_123053.TensorProdList R (p + 1) G ≃ₐ[R]
          G 0 ⊗[R] OMA.S_mo_123053.TensorProdList R p (fun i => G i.succ) :=
        { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
          map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
      (Algebra.TensorProduct.lift (Bialgebra.counitAlgHom R (G 0))
        (tensorCounit p (fun i => G i.succ)) fun _ _ => Commute.all _ _).comp eStep.toAlgHom

private lemma tensorProd_false :
    ∀ (n : ℕ) (F : Fin n → Type) [∀ i, Ring (F i)] [∀ i, HopfAlgebra R (F i)],
      (B ≃ₐ[R] OMA.S_mo_123053.TensorProdList R n F) → (∀ i, ∃ g : F i, Algebra.adjoin R {g} = ⊤) → False := by
  have adjoin_pull : ∀ {C : Type} [Ring C] [Algebra R C] (φ : B ≃ₐ[R] C) (g : C),
      Algebra.adjoin R {g} = ⊤ → Algebra.adjoin R {φ.symm g} = ⊤ := fun φ g hg =>
    eq_top_iff.mpr fun b _ => by
      have h : ∀ x ∈ Algebra.adjoin R {g}, φ.symm x ∈ Algebra.adjoin R {φ.symm g} := fun x hx =>
        Algebra.adjoin_induction (fun _ hy => by rw [Set.mem_singleton_iff.mp hy]; exact Algebra.subset_adjoin rfl)
          (fun r => by simp)
          (fun _ _ _ _ hx hy => by rw [map_add]; exact add_mem hx hy)
          (fun _ _ _ _ hx hy => by rw [map_mul]; exact mul_mem hx hy) hx
      simpa using h (φ b) (hg ▸ Algebra.mem_top)
  intro n; induction n with
  | zero =>
    intro F _ _ e _
    let e0 : OMA.S_mo_123053.TensorProdList R 0 F ≃ₐ[R] R :=
      { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
    exact spec0_B_no_single_gen ⟨(e.trans e0).symm 0,
      adjoin_pull (e.trans e0) 0 (eq_top_iff.mpr fun r _ => Subalgebra.algebraMap_mem _ r)⟩
  | succ m ih =>
    intro F _ _ e hgen
    let Rest := OMA.S_mo_123053.TensorProdList R m (fun i => F i.succ)
    let eStep : OMA.S_mo_123053.TensorProdList R (m + 1) F ≃ₐ[R] F 0 ⊗[R] Rest :=
      { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
    let e' : B ≃ₐ[R] F 0 ⊗[R] Rest := e.trans eStep
    let ε₀ : F 0 →ₐ[R] R := Bialgebra.counitAlgHom R (F 0)
    let εR : Rest →ₐ[R] R := tensorCounit m (fun i => F i.succ)
    let ι₀ : F 0 →ₐ[R] B := e'.symm.toAlgHom.comp Algebra.TensorProduct.includeLeft
    let π₀ : B →ₐ[R] F 0 := (Algebra.TensorProduct.rid R R (F 0)).toAlgHom.comp
      ((Algebra.TensorProduct.map (.id R (F 0)) εR).comp e'.toAlgHom)
    have hι₀ : Function.Injective ι₀ := fun x y h => by have := congrArg π₀ h; simpa [ι₀, π₀] using this
    let ιR : Rest →ₐ[R] B := e'.symm.toAlgHom.comp Algebra.TensorProduct.includeRight
    let πR : B →ₐ[R] Rest := (Algebra.TensorProduct.lid R Rest).toAlgHom.comp
      ((Algebra.TensorProduct.map ε₀ (.id R Rest)).comp e'.toAlgHom)
    have hιR : Function.Injective ιR := fun x y h => by have := congrArg πR h; simpa [ιR, πR] using this
    let c₀ : CommRing (F 0) := { ‹∀ i, Ring (F i)› 0 with mul_comm := fun x y => hι₀ (by rw [map_mul, mul_comm, ← map_mul]) }
    let cR : CommRing Rest := { OMA.S_mo_123053.instRingTensorProdList R m (fun i => F i.succ) with
      mul_comm := fun x y => hιR (by rw [map_mul, mul_comm, ← map_mul]) }
    rcases @split_t1_trivial (F 0) Rest c₀ inferInstance cR inferInstance e' ε₀ εR with hspec0 | hspecR
    · obtain ⟨e0⟩ := @descent_factor (F 0) c₀ inferInstance ι₀ hι₀ ε₀ hspec0
      exact ih (fun i => F i.succ) (e'.trans ((Algebra.TensorProduct.congr e0 (.refl : Rest ≃ₐ[R] Rest)).trans
        (Algebra.TensorProduct.lid R Rest))) (fun i => hgen i.succ)
    · obtain ⟨eR⟩ := @descent_factor Rest cR inferInstance ιR hιR εR hspecR
      obtain ⟨g, hg⟩ := hgen 0
      exact spec0_B_no_single_gen ⟨(e'.trans ((Algebra.TensorProduct.congr (.refl : F 0 ≃ₐ[R] F 0) eR).trans
        (Algebra.TensorProduct.rid R R (F 0)))).symm g, adjoin_pull _ g hg⟩

end OMA.P_mo_123053

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_123053.main) := by
  intro hmain
  obtain ⟨n, F, _, _, ⟨e⟩, hgen⟩ := hmain (ZMod 2) OMA.P_mo_123053.B OMA.P_mo_123053.𝒜 inferInstance
    OMA.P_mo_123053.A0_eq_span OMA.P_mo_123053.counit_graded OMA.P_mo_123053.antipode_graded
    OMA.P_mo_123053.comul_graded
  exact OMA.P_mo_123053.tensorProd_false n F e hgen
