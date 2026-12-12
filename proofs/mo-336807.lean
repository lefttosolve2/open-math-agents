import OMAStatements.S_mo_336807
import Mathlib
-- Credit: @pankajarm

namespace X187w1C
open OMA.S_mo_336807

def toE {n : Nat} (σ : Perm n) : Equiv.Perm (Fin n) :=
  ⟨σ.toFun, σ.invFun, σ.left_inv, σ.right_inv⟩

def ofE {n : Nat} (e : Equiv.Perm (Fin n)) : Perm n :=
  ⟨e, e.symm, e.symm_apply_apply, e.apply_symm_apply⟩

theorem toE_apply {n : Nat} (σ : Perm n) (x : Fin n) : toE σ x = σ.toFun x := rfl

theorem perm_ext {n : Nat} (σ τ : Perm n) (h : ∀ x, σ.toFun x = τ.toFun x) : σ = τ := by
  obtain ⟨f, g, l, r⟩ := σ
  obtain ⟨f', g', l', r'⟩ := τ
  have hf : f = f' := funext h
  subst hf
  have hg : g = g' := funext fun x => by
    have := l (g' x)
    rw [r'] at this
    exact this
  subst hg
  rfl

def eps (b : Bool) : ℤˣ := if b then -1 else 1

theorem eps_xor (a b : Bool) : eps (xor a b) = eps a * eps b := by
  cases a <;> cases b <;> simp [eps]

theorem eps_inj (a b : Bool) (h : eps a = eps b) : a = b := by
  cases a <;> cases b <;> simp_all [eps]

theorem eps_xorNat (f : Nat → Bool) (m : Nat) :
    eps (xorNat f m) = ∏ i ∈ Finset.range m, eps (f i) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Finset.prod_range_succ, ← ih]; exact eps_xor _ _

theorem eps_permSign {n : Nat} (σ : Perm n) : eps (permSign σ) = Equiv.Perm.signAux (toE σ) := by
  have inj : ∀ a b : Fin n, σ.toFun a = σ.toFun b → a = b := fun a b h => by
    rw [← σ.left_inv a, h, σ.left_inv]
  unfold permSign
  rw [eps_xorNat]
  simp_rw [eps_xorNat]
  rw [← Fin.prod_univ_eq_prod_range]
  simp_rw [← Fin.prod_univ_eq_prod_range]
  unfold Equiv.Perm.signAux
  have hp : Equiv.Perm.finPairsLT n = Finset.univ.filter (fun x : Σ _ : Fin n, Fin n => x.2 < x.1) := by
    ext x; simp [Equiv.Perm.mem_finPairsLT]
  rw [hp, Finset.prod_filter, ← Finset.univ_sigma_univ, Finset.prod_sigma, Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  simp only [toE_apply]
  by_cases hji : j < i
  · have hlt : (j : Nat) < i ∧ (i : Nat) < n := ⟨hji, i.isLt⟩
    rw [dif_pos hlt]
    have hne : σ.toFun i ≠ σ.toFun j := fun h => absurd (inj _ _ h) (ne_of_gt hji)
    by_cases hs : σ.toFun i < σ.toFun j
    · have hs' : (σ.toFun ⟨i.val, hlt.2⟩).val < (σ.toFun ⟨j.val, Nat.lt_trans hlt.1 hlt.2⟩).val := hs
      simp [eps, hs', hji, le_of_lt hs]
    · have hs' : ¬ (σ.toFun ⟨i.val, hlt.2⟩).val < (σ.toFun ⟨j.val, Nat.lt_trans hlt.1 hlt.2⟩).val := hs
      have hs3 : σ.toFun j < σ.toFun i := lt_of_le_of_ne (le_of_not_gt hs) (Ne.symm hne)
      simp [eps, hs', hji, not_le.2 hs3]
  · have hlt : ¬ ((j : Nat) < i ∧ (i : Nat) < n) := fun h => hji h.1
    rw [dif_neg hlt]
    simp [eps, hji]

theorem toE_mul {n : Nat} (σ τ : Perm n) : toE (mulPerm σ τ) = toE σ * toE τ :=
  Equiv.ext fun _ => rfl

theorem sign_mul {n : Nat} (σ τ : Perm n) :
    permSign (mulPerm σ τ) = xor (permSign σ) (permSign τ) := by
  apply eps_inj
  rw [eps_xor, eps_permSign, eps_permSign, eps_permSign, toE_mul, Equiv.Perm.signAux_mul]

theorem sign_id (n : Nat) : permSign (idPerm n) = false := by
  apply eps_inj
  rw [eps_permSign, show toE (idPerm n) = 1 from Equiv.ext fun _ => rfl,
    Equiv.Perm.signAux_one]
  rfl

theorem sign_inv {n : Nat} (σ : Perm n) : permSign (invPerm σ) = permSign σ := by
  apply eps_inj
  rw [eps_permSign, eps_permSign, show toE (invPerm σ) = (toE σ)⁻¹ from Equiv.ext fun _ => rfl,
    Equiv.Perm.signAux_inv]

theorem sign_conj {n : Nat} (β σ : Perm n) : permSign (conjPerm β σ) = permSign σ := by
  unfold conjPerm
  rw [sign_mul, sign_mul, sign_inv]
  cases permSign β <;> cases permSign σ <;> rfl

theorem sign_ofE {n : Nat} (e : Equiv.Perm (Fin n)) :
    eps (permSign (ofE e)) = Equiv.Perm.signAux e := eps_permSign (ofE e)

theorem sumFinAux_eq {n : Nat} (h : Fin n → Int) (m : Nat) (hm : m ≤ n) :
    sumFinAux h m hm = ∑ i : Fin m, h (Fin.castLE hm i) := by
  induction m with
  | zero => simp [sumFinAux]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [sumFinAux]
    rw [ih]
    rfl

theorem sumFin_eq {n : Nat} (h : Fin n → Int) : sumFin h = ∑ i : Fin n, h i := by
  unfold sumFin
  rw [sumFinAux_eq]
  rfl

theorem sumFin_reindex {n : Nat} (β : Perm n) (h : Fin n → Int) :
    sumFin (fun z => h (β.invFun z)) = sumFin h := by
  rw [sumFin_eq, sumFin_eq]
  exact Equiv.sum_comp (toE β).symm h

theorem conj_toFun {n : Nat} (β σ : Perm n) (x : Fin n) :
    (conjPerm β σ).toFun x = β.invFun (σ.toFun (β.toFun x)) := rfl

theorem part1_if {n : Nat} (I₁ I₂ : CoreFreeInclusion n) (β : Perm n)
    (hβ : ∀ g₂ : I₂.Carrier, ∃ g₁ : I₁.Carrier, conjPerm β (I₂.act g₂) = I₁.act g₁) :
    HasUnitalPlanarEmbedding I₁ I₂ := by
  refine ⟨β, ?_, ?_, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_, ?_⟩
  · intro k f hf g t
    obtain ⟨g₁, hg⟩ := hβ g
    have e : ∀ x, β.invFun ((I₂.act g).toFun x) = (I₁.act g₁).toFun (β.invFun x) := by
      intro x
      rw [← hg, conj_toFun, β.right_inv]
    unfold transportBox
    simp only [e]
    exact hf g₁ (fun r => β.invFun (t r))
  · intro k f g h
    funext s
    have := congrFun h (fun r => β.toFun (s r))
    unfold transportBox at this
    simp only [β.left_inv] at this
    exact this
  · intro k r₁ r₂
    funext t
    unfold transportBox deltaBox
    have : β.invFun (t r₁) = β.invFun (t r₂) ↔ t r₁ = t r₂ := by
      constructor
      · intro h; rw [← β.right_inv (t r₁), h, β.right_inv]
      · intro h; rw [h]
    simp only [this]
  · intro f g
    funext t
    unfold transportBox contractBox2
    rw [← sumFin_reindex β]
    congr 1
    funext z
    simp only [apply_ite β.invFun]

theorem part1_only {n : Nat} (I₁ I₂ : CoreFreeInclusion n) (h : HasUnitalPlanarEmbedding I₁ I₂) :
    ∃ β : Perm n, ∀ g₂ : I₂.Carrier, ∃ g₁ : I₁.Carrier,
      conjPerm β (I₂.act g₂) = I₁.act g₁ := by
  classical
  obtain ⟨β, hinv, -⟩ := h
  let f : BoxTensor n n := fun t => if ∃ g₁ : I₁.Carrier, (I₁.act g₁).toFun = t then 1 else 0
  have hf : IsInvariantBox I₁ f := by
    intro g t
    have : (∃ g₁ : I₁.Carrier, (I₁.act g₁).toFun = fun r => (I₁.act g).toFun (t r)) ↔
        ∃ g₁ : I₁.Carrier, (I₁.act g₁).toFun = t := by
      constructor
      · rintro ⟨g₁, hg⟩
        refine ⟨I₁.mul (I₁.inv g) g₁, ?_⟩
        rw [I₁.act_mul, I₁.act_inv]
        funext x
        show (I₁.act g).invFun ((I₁.act g₁).toFun x) = t x
        rw [hg, (I₁.act g).left_inv]
      · rintro ⟨g₁, hg⟩
        refine ⟨I₁.mul g g₁, ?_⟩
        rw [I₁.act_mul]
        funext x
        show (I₁.act g).toFun ((I₁.act g₁).toFun x) = _
        rw [hg]
    simp only [f]
    rw [if_congr this rfl rfl]
  have hf2 := hinv n f hf
  refine ⟨β, fun g₂ => ?_⟩
  have e := hf2 g₂ β.toFun
  unfold transportBox at e
  have h1 : f (fun r => β.invFun (β.toFun r)) = 1 := by
    simp only [β.left_inv, f]
    rw [if_pos ⟨I₁.one, by rw [I₁.act_one]; rfl⟩]
  rw [h1] at e
  have h2 : ∃ g₁ : I₁.Carrier, (I₁.act g₁).toFun =
      fun r => β.invFun ((I₂.act g₂).toFun (β.toFun r)) := by
    by_contra hc
    have : f (fun r => β.invFun ((I₂.act g₂).toFun (β.toFun r))) = 0 := if_neg hc
    rw [this] at e
    exact absurd e (by decide)
  obtain ⟨g₁, hg⟩ := h2
  exact ⟨g₁, perm_ext _ _ fun x => by rw [hg]; rfl⟩

theorem conj_id {n : Nat} (σ : Perm n) : conjPerm (idPerm n) σ = σ :=
  perm_ext _ _ fun _ => rfl

theorem symTrans (n : Nat) : IsTransitive (symInclusion n) := by
  intro x y
  refine ⟨ofE (Equiv.swap x y), ?_⟩
  show (Equiv.swap x y) x = y
  exact Equiv.swap_apply_left x y

theorem sym_into {n : Nat} (I : CoreFreeInclusion n) :
    HasUnitalPlanarEmbedding (symInclusion n) I :=
  part1_if _ _ (idPerm n) fun g₂ => ⟨I.act g₂, conj_id _⟩

theorem into_sym {n : Nat} (I : CoreFreeInclusion n) :
    HasUnitalPlanarEmbedding I (symInclusion n) ↔ ∀ σ : Perm n, ∃ g : I.Carrier, I.act g = σ := by
  constructor
  · intro h σ
    obtain ⟨β, hβ⟩ := part1_only I (symInclusion n) h
    obtain ⟨g, hg⟩ := hβ (mulPerm β (mulPerm σ (invPerm β)))
    refine ⟨g, hg.symm.trans (perm_ext _ _ fun x => ?_)⟩
    show β.invFun (β.toFun (σ.toFun (β.invFun (β.toFun x)))) = σ.toFun x
    rw [β.left_inv, β.left_inv]
  · intro h
    refine part1_if I (symInclusion n) (idPerm n) fun g₂ => ?_
    obtain ⟨g, hg⟩ := h g₂
    exact ⟨g, (conj_id _).trans hg.symm⟩

def altInc (n : Nat) : CoreFreeInclusion n where
  Carrier := AltPerm n
  one := ⟨idPerm n, sign_id n⟩
  mul := fun a b => ⟨mulPerm a.1 b.1, by rw [sign_mul, a.2, b.2]; rfl⟩
  inv := fun a => ⟨invPerm a.1, by rw [sign_inv, a.2]⟩
  act := Subtype.val
  act_one := rfl
  act_mul := fun _ _ => rfl
  act_inv := fun _ => rfl
  faithful := fun _ _ h => Subtype.ext h

theorem altTrans (n : Nat) (hn : 3 ≤ n) : IsTransitive (altInc n) := by
  intro x y
  by_cases hxy : x = y
  · subst hxy
    exact ⟨(altInc n).one, rfl⟩
  have hz : ∃ z : Fin n, z ≠ x ∧ z ≠ y := by
    by_contra hc
    push Not at hc
    have h0 := hc ⟨0, by omega⟩
    have h1 := hc ⟨1, by omega⟩
    have h2 := hc ⟨2, by omega⟩
    have hxy' : x.val ≠ y.val := fun h => hxy (Fin.ext h)
    by_cases a0 : (⟨0, by omega⟩ : Fin n) = x <;> by_cases a1 : (⟨1, by omega⟩ : Fin n) = x <;>
      by_cases a2 : (⟨2, by omega⟩ : Fin n) = x <;>
      simp_all [Fin.ext_iff] <;> omega
  obtain ⟨z, hzx, hzy⟩ := hz
  let e : Equiv.Perm (Fin n) := Equiv.swap x z * Equiv.swap x y
  have he : permSign (ofE e) = false := by
    apply eps_inj
    rw [sign_ofE, Equiv.Perm.signAux_mul, Equiv.Perm.signAux_swap (Ne.symm hzx),
      Equiv.Perm.signAux_swap hxy]
    rfl
  refine ⟨⟨ofE e, he⟩, ?_⟩
  show e x = y
  simp only [e, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hxy) (Ne.symm hzy)

theorem altIff {n : Nat} (I : CoreFreeInclusion n) :
    HasUnitalPlanarEmbedding (altInc n) I ↔ ∀ g : I.Carrier, permSign (I.act g) = false := by
  constructor
  · intro h g
    obtain ⟨β, hβ⟩ := part1_only (altInc n) I h
    obtain ⟨g₁, hg⟩ := hβ g
    rw [← sign_conj β, hg]
    exact g₁.2
  · intro h
    exact part1_if (altInc n) I (idPerm n) fun g₂ => ⟨⟨I.act g₂, h g₂⟩, conj_id _⟩

theorem altSep (n : Nat) (hn : 2 ≤ n) : ¬ HasUnitalPlanarEmbedding (altInc n) (symInclusion n) := by
  intro h
  have h1 := (altIff (symInclusion n)).1 h (ofE (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩))
  have h2 := sign_ofE (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩)
  rw [Equiv.Perm.signAux_swap (by simp [Fin.ext_iff])] at h2
  have h3 : permSign ((symInclusion n).act (ofE (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩))) =
    permSign (ofE (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩)) := rfl
  rw [h3] at h1
  rw [h1] at h2
  exact absurd h2 (by decide)

theorem solve336807 : ∀ n : Nat,
      (∀ I₁ I₂ : CoreFreeInclusion n,
        HasUnitalPlanarEmbedding I₁ I₂ ↔
          ∃ β : Perm n, ∀ g₂ : I₂.Carrier, ∃ g₁ : I₁.Carrier,
            conjPerm β (I₂.act g₂) = I₁.act g₁) ∧
      IsTransitive (symInclusion n) ∧
      (∀ I : CoreFreeInclusion n,
        HasUnitalPlanarEmbedding (symInclusion n) I ∧
        (HasUnitalPlanarEmbedding I (symInclusion n) ↔
          ∀ σ : Perm n, ∃ g : I.Carrier, I.act g = σ)) ∧
      (∃ A : CoreFreeInclusion n,
        IsAltInclusion A ∧
        (3 ≤ n → IsTransitive A) ∧
        (∀ I : CoreFreeInclusion n,
          HasUnitalPlanarEmbedding A I ↔
            ∀ g : I.Carrier, permSign (I.act g) = false) ∧
        (2 ≤ n → ¬ HasUnitalPlanarEmbedding A (symInclusion n))) := fun n =>
  ⟨fun I₁ I₂ => ⟨part1_only I₁ I₂, fun ⟨β, hβ⟩ => part1_if I₁ I₂ β hβ⟩, symTrans n,
    fun I => ⟨sym_into I, into_sym I⟩,
    ⟨altInc n, ⟨rfl, fun _ => rfl⟩, altTrans n, altIff, altSep n⟩⟩

end X187w1C

theorem OMA.solution : type_of% @OMA.S_mo_336807.main := X187w1C.solve336807
