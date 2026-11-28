import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1
import Mathlib

/-! Relative lifting on prime boxes of (s+1)(s+3) coordinates. H1 supplies the scalar base. H2 advances the number of distinct polynomial weights using the previous-stage rule. The final stage squares the gain on a sliced box and projects to the one-dimensional interval. Mathematics and original Lean by OpenAI, 3344da59991ed94f9ba711217b29c1d760badfa6. Registry port and specialization by Thomas Fredrickson with Codex. R3 by @mucoucah. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1
open Real Set MvPolynomial
open scoped BigOperators Classical NNReal

def H1 : Prop :=
  ∀ s : ℕ, 1 ≤ s → ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 →
  let n := (s+1)*(s+3)
  let B := fun {I : Type} [Fintype I] [DecidableEq I] (N : I → ℕ) => Fintype.piFinset fun i => Finset.Ico (0:ℤ) (N i)
  let W := fun (I : Type) (d t : ℕ) (p : ℝ) (g : (I → ℝ) → ℝ) =>
    ∃ (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (I ⊕ Fin i.val) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
    Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ s) ∧ (Finset.univ.image w).card ≤ t ∧
    (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
    (∀ z, φ z ∈ Icc 0 1) ∧ (∀ z, φ z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L φ ∧ d+log (1+(L:ℝ)) ≤ p ∧
    ∀ v, g v = ∑' z : Fin d → ℤ, φ (fun i => (z i:ℝ)-aeval (Sum.elim v (fun j : Fin i.val => (z (j.castLE i.isLt.le):ℝ))) (P i))
  let Q := fun {I : Type} [Fintype I] (N : I → ℕ) (f : (I → ℤ) → ℝ) (b : ℝ) (D : ℕ) (p : ℝ) =>
    ∃ (q d : ℕ) (u M : I → ℕ), ∃ g, 0 < q ∧ (∀ i j, j < M i → u i+q*j < N i) ∧ (∀ i, exp (-p)*N i ≤ M i) ∧ d ≤ D ∧ W I d s p g ∧
    exp (-p) ≤ 𝔼 j : (i:I) → Fin (M i), (f (fun i => (u i+q*(j i).val : ℕ))-b)*g (fun i => ((j i).val:ℝ))
  let F := fun {I : Type} [Fintype I] [DecidableEq I] (N : I → ℕ) (f : (I → ℤ) → ℝ) =>
    (∀ z ∈ B N, f z ∈ Icc 0 1) ∧ ∀ u v : I → ℤ, v ≠ 0 → ∃ i : Fin (s+2), u+(i.val:ℤ) • v ∉ {z | z ∈ B N ∧ f z ≠ 0}
  let R := fun (t E : ℕ) => ∀ (p a b : ℝ) (D : ℕ), 2 ≤ p → exp (-p) ≤ a → a ≤ b → b ≤ 1 →
    (∀ N : Fin n → ℕ, (∀ i, (N i).Prime) → Function.Injective N → (∀ i j, N i ≤ 2^(n+1)*N j) → (∀ i, exp p ≤ N i) →
      ∀ f, F N f → a ≤ 𝔼 z ∈ B N, f z → Q N f b D p) →
    ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I], (Fintype.card I:ℝ) ≤ p → ∀ (N : I → ℕ), (∀ i, exp ((p+2)^E) ≤ N i) →
    ∀ f, F N f → ∀ d g, W I d t p g → exp (-p) ≤ 𝔼 z ∈ B N, (f z-a)*g (fun i => (z i:ℝ)) →
    Q N f ((1-τ)^(t+1)*b) (D+s*d) ((p+2)^E)
  ∃ E : ℕ, 2 ≤ E ∧ R 0 E

def H2 : Prop :=
  ∀ s : ℕ, 1 ≤ s → ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 →
  let n := (s+1)*(s+3)
  let B := fun {I : Type} [Fintype I] [DecidableEq I] (N : I → ℕ) => Fintype.piFinset fun i => Finset.Ico (0:ℤ) (N i)
  let W := fun (I : Type) (d t : ℕ) (p : ℝ) (g : (I → ℝ) → ℝ) =>
    ∃ (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (I ⊕ Fin i.val) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
    Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ s) ∧ (Finset.univ.image w).card ≤ t ∧
    (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
    (∀ z, φ z ∈ Icc 0 1) ∧ (∀ z, φ z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L φ ∧ d+log (1+(L:ℝ)) ≤ p ∧
    ∀ v, g v = ∑' z : Fin d → ℤ, φ (fun i => (z i:ℝ)-aeval (Sum.elim v (fun j : Fin i.val => (z (j.castLE i.isLt.le):ℝ))) (P i))
  let Q := fun {I : Type} [Fintype I] (N : I → ℕ) (f : (I → ℤ) → ℝ) (b : ℝ) (D : ℕ) (p : ℝ) =>
    ∃ (q d : ℕ) (u M : I → ℕ), ∃ g, 0 < q ∧ (∀ i j, j < M i → u i+q*j < N i) ∧ (∀ i, exp (-p)*N i ≤ M i) ∧ d ≤ D ∧ W I d s p g ∧
    exp (-p) ≤ 𝔼 j : (i:I) → Fin (M i), (f (fun i => (u i+q*(j i).val : ℕ))-b)*g (fun i => ((j i).val:ℝ))
  let F := fun {I : Type} [Fintype I] [DecidableEq I] (N : I → ℕ) (f : (I → ℤ) → ℝ) =>
    (∀ z ∈ B N, f z ∈ Icc 0 1) ∧ ∀ u v : I → ℤ, v ≠ 0 → ∃ i : Fin (s+2), u+(i.val:ℤ) • v ∉ {z | z ∈ B N ∧ f z ≠ 0}
  let R := fun (t E : ℕ) => ∀ (p a b : ℝ) (D : ℕ), 2 ≤ p → exp (-p) ≤ a → a ≤ b → b ≤ 1 →
    (∀ N : Fin n → ℕ, (∀ i, (N i).Prime) → Function.Injective N → (∀ i j, N i ≤ 2^(n+1)*N j) → (∀ i, exp p ≤ N i) →
      ∀ f, F N f → a ≤ 𝔼 z ∈ B N, f z → Q N f b D p) →
    ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I], (Fintype.card I:ℝ) ≤ p → ∀ (N : I → ℕ), (∀ i, exp ((p+2)^E) ≤ N i) →
    ∀ f, F N f → ∀ d g, W I d t p g → exp (-p) ≤ 𝔼 z ∈ B N, (f z-a)*g (fun i => (z i:ℝ)) →
    Q N f ((1-τ)^(t+1)*b) (D+s*d) ((p+2)^E)
  ∀ t < s, ∀ E : ℕ, 2 ≤ E → R t E → ∃ J : ℕ, 2 ≤ J ∧ R (t+1) J

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1.H2 := by
  classical
  intro base step k hk s n box prime H hH
  have hs : 1 ≤ s := by dsimp only [s]; omega
  have he : s+2=k := by dsimp only [s]; omega
  have discount : ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 / 2 ∧
      let κ := (1-τ)^(s+1)
      0 < κ ∧ κ < 1 ∧ 1 < κ*H ∧ 1 ≤ κ^2*H := by
    have hH0 : 0 < H := by linarith
    have hn : (1 : ℝ) ≤ (s + 1 : ℕ) := by exact_mod_cast Nat.succ_pos s
    let τ := (H - 1) / (4 * (s + 1 : ℕ) * H)
    have ht : 0 < τ := div_pos (by linarith) (by positivity)
    have ht4 : τ ≤ 1 / 4 := by
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (s + 1 : ℕ) * H)).mpr
      have hm := mul_le_mul_of_nonneg_right hn hH0.le
      nlinarith
    have ht1 : 0 < 1 - τ := by linarith
    let κ := (1 - τ) ^ (s + 1)
    have hk : 0 < κ := pow_pos ht1 _
    have hk1 : κ < 1 := pow_lt_one₀ ht1.le (by linarith) (by omega)
    have hbern := one_add_mul_le_pow (a := -τ) (by linarith : -2 ≤ -τ) (2 * (s + 1))
    have hpow : (1 + -τ) ^ (2 * (s + 1)) = κ ^ 2 := by
      rw [Nat.mul_comm, pow_mul]
      rfl
    rw [hpow] at hbern
    have heq : 4 * (s + 1 : ℕ) * H * τ = H - 1 := by
      dsimp only [τ]
      field_simp
    have hmul := mul_le_mul_of_nonneg_right hbern hH0.le
    push_cast at hmul heq
    have hsq : 1 ≤ κ ^ 2 * H := by nlinarith
    have hkk : κ ^ 2 < κ := by nlinarith
    have hgain : 1 < κ * H := hsq.trans_lt (mul_lt_mul_of_pos_right hkk hH0)
    exact ⟨τ, ht, by linarith, hk, hk1, hgain, hsq⟩
  obtain ⟨τ,hτ,hh,hκ,hκ1,_,hκH⟩ := discount
  let κ := (1-τ)^(s+1)
  let B := fun {I : Type} [Fintype I] [DecidableEq I] (N : I → ℕ) => Fintype.piFinset fun i => Finset.Ico (0:ℤ) (N i)
  let W := fun (I : Type) (d t : ℕ) (p : ℝ) (g : (I → ℝ) → ℝ) =>
    ∃ (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (I ⊕ Fin i.val) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
    Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ s) ∧ (Finset.univ.image w).card ≤ t ∧
    (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
    (∀ z, φ z ∈ Icc 0 1) ∧ (∀ z, φ z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L φ ∧ d+log (1+(L:ℝ)) ≤ p ∧
    ∀ v, g v = ∑' z : Fin d → ℤ, φ (fun i => (z i:ℝ)-aeval (Sum.elim v (fun j : Fin i.val => (z (j.castLE i.isLt.le):ℝ))) (P i))
  let Q := fun {I : Type} [Fintype I] (N : I → ℕ) (f : (I → ℤ) → ℝ) (b : ℝ) (D : ℕ) (p : ℝ) =>
    ∃ (q d : ℕ) (u M : I → ℕ), ∃ g, 0 < q ∧ (∀ i j, j < M i → u i+q*j < N i) ∧ (∀ i, exp (-p)*N i ≤ M i) ∧ d ≤ D ∧ W I d s p g ∧
    exp (-p) ≤ 𝔼 j : (i:I) → Fin (M i), (f (fun i => (u i+q*(j i).val : ℕ))-b)*g (fun i => ((j i).val:ℝ))
  let F := fun {I : Type} [Fintype I] [DecidableEq I] (N : I → ℕ) (f : (I → ℤ) → ℝ) =>
    (∀ z ∈ B N, f z ∈ Icc 0 1) ∧ ∀ u v : I → ℤ, v ≠ 0 → ∃ i : Fin (s+2), u+(i.val:ℤ) • v ∉ {z | z ∈ B N ∧ f z ≠ 0}
  let R := fun (t E : ℕ) => ∀ (p a b : ℝ) (D : ℕ), 2 ≤ p → exp (-p) ≤ a → a ≤ b → b ≤ 1 →
    (∀ N : Fin n → ℕ, (∀ i, (N i).Prime) → Function.Injective N → (∀ i j, N i ≤ 2^(n+1)*N j) → (∀ i, exp p ≤ N i) →
      ∀ f, F N f → a ≤ 𝔼 z ∈ B N, f z → Q N f b D p) →
    ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I], (Fintype.card I:ℝ) ≤ p → ∀ (N : I → ℕ), (∀ i, exp ((p+2)^E) ≤ N i) →
    ∀ f, F N f → ∀ d g, W I d t p g → exp (-p) ≤ 𝔼 z ∈ B N, (f z-a)*g (fun i => (z i:ℝ)) →
    Q N f ((1-τ)^(t+1)*b) (D+s*d) ((p+2)^E)
  have hall (t : ℕ) : t ≤ s → ∃ E : ℕ, 2 ≤ E ∧ R t E := by
    induction t with
    | zero => intro _; exact base s hs τ hτ hh
    | succ t ih =>
      intro ht
      obtain ⟨E,hE,rt⟩ := ih (by omega)
      exact step s hs τ hτ hh t (by omega) E hE rt
  obtain ⟨E,hE,power⟩ := hall s le_rfl
  refine ⟨κ,E,hκ,hκ1,hκH,hE,?_⟩
  have qeq (I : Type) [Fintype I] (N : I → ℕ) (f : (I → ℤ) → ℝ) (b : ℝ) (D : ℕ) (p : ℝ) :
      Q N f b D p ↔ box I p b N f D := by
    constructor
    · rintro ⟨q,d,u,M,g,hq,hi,hl,hd,⟨w,P,φ,L,hm,hw,_,hP,hφ,hz,hL,hp,hg⟩,hsc⟩
      refine ⟨q,d,M,u,w,P,φ,L,hq,hi,hl,hd,hm,hw,hP,hφ,hz,hL,hp,?_⟩
      simpa only [hg] using hsc
    · rintro ⟨q,d,M,u,w,P,φ,L,hq,hi,hl,hd,hm,hw,hP,hφ,hz,hL,hp,hsc⟩
      let g := fun v : I → ℝ => ∑' z : Fin d → ℤ, φ (fun i => (z i:ℝ)-aeval
        (Sum.elim v (fun j : Fin i.val => (z (j.castLE i.isLt.le):ℝ))) (P i))
      have ht : (Finset.univ.image w).card ≤ s := by
        have hsub : Finset.univ.image w ⊆ Finset.Icc 1 s := by
          intro x hx
          obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_Icc.mpr (hw i)
        simpa only [Nat.card_Icc,Nat.add_sub_cancel] using Finset.card_le_card hsub
      exact ⟨q,d,u,M,g,hq,hi,hl,hd,⟨w,P,φ,L,hm,hw,ht,hP,hφ,hz,hL,hp,fun _ => rfl⟩,hsc⟩
  have raw {p a b : ℝ} {D : ℕ} (h : prime p a b D) :
      ∀ N : Fin n → ℕ, (∀ i, (N i).Prime) → Function.Injective N → (∀ i j, N i ≤ 2^(n+1)*N j) →
      (∀ i, exp p ≤ N i) → ∀ f, F N f → a ≤ 𝔼 z ∈ B N, f z → Q N f b D p := by
    intro N hp hin hc hN f hf hmean
    exact (qeq _ _ _ _ _ _).mpr (h N hp hin hc hN f hf.1 (by intro u v hv; obtain ⟨i,hi⟩ := hf.2 u v hv; exact ⟨⟨i.val,by omega⟩,hi⟩) hmean)
  have memb {I : Type} [Fintype I] [DecidableEq I] (N : I → ℕ) (z : I → ℤ) :
      z ∈ B N ↔ ∀ i, 0 ≤ z i ∧ z i < N i := by simp [B,Fintype.mem_piFinset]
  have expectFin {I : Type} [Fintype I] [DecidableEq I] (N : I → ℕ) (f : (I → ℤ) → ℝ) :
      (𝔼 z ∈ B N, f z) = 𝔼 t : (i:I) → Fin (N i), f (fun i => ((t i).val:ℤ)) := by
    symm
    apply Finset.expect_bij (fun t _ i => ((t i).val:ℤ))
    · intro t _; exact (memb _ _).mpr (fun i => ⟨Int.natCast_nonneg _, by exact_mod_cast (t i).isLt⟩)
    · intros; rfl
    · intro t _ v _ h; funext i; apply Fin.ext; exact_mod_cast congrFun h i
    · intro z hz
      have hh := (memb _ _).mp hz
      refine ⟨fun i => ⟨(z i).toNat, by have := hh i; omega⟩,Finset.mem_univ _,?_⟩
      funext i; exact Int.toNat_of_nonneg (hh i).1
  intro x a b D hx hn ha hab hb hfirst
  let U := (x+2)^E
  have U0 : 0 ≤ U := pow_nonneg (by linarith) _
  constructor
  · intro N V hN hne hsub hfree hmean hsize
    let side := fun _ : Unit => N
    let f := fun z : Unit → ℤ => if (z ()).toNat ∈ V then (1:ℝ) else 0
    have hf : F side f := by
      constructor
      · intro z _; unfold f; split <;> norm_num
      · intro u v hv
        by_contra hall
        have hmem (i : ℕ) (hi : i < k) :
            0 ≤ u () + (i:ℤ)*v () ∧ (u () + (i:ℤ)*v ()).toNat ∈ V := by
          have hz : u + (i:ℤ) • v ∈ {z | z ∈ B side ∧ f z ≠ 0} := by
            by_contra h
            exact hall ⟨⟨i,by omega⟩,h⟩
          have hz0 := ((memb _ _).mp hz.1 ()).1
          exact ⟨hz0,by simpa [Pi.add_apply,Pi.smul_apply,smul_eq_mul,f] using hz.2⟩
        have hv0 : v () ≠ 0 := by
          intro h; apply hv; funext j; cases j; exact h
        apply hfree
        rcases lt_or_gt_of_ne hv0 with hdneg | hdpos
        · let b := u () + ((k - 1 : ℕ) : ℤ) * v ()
          have hb : 0 ≤ b := (hmem (k - 1) (by omega)).1
          refine ⟨b.toNat, (-v ()).toNat, by omega, ?_⟩
          intro i hi
          have hj : k - 1 - i < k := by omega
          have he : (b.toNat + i * (-v ()).toNat : ℕ) =
              (u () + ((k - 1 - i : ℕ) : ℤ) * v ()).toNat := by
            have hindex : ((k - 1 - i : ℕ) : ℤ) + (i : ℤ) = ((k - 1 : ℕ) : ℤ) := by omega
            have hecast : ((b.toNat + i * (-v ()).toNat : ℕ) : ℤ) =
                u () + ((k - 1 - i : ℕ) : ℤ) * v () := by
              push_cast
              rw [Int.toNat_of_nonneg hb, Int.toNat_of_nonneg (by omega : 0 ≤ -v ())]
              dsimp only [b]
              nlinarith [hindex]
            simpa only [Int.toNat_natCast] using congrArg Int.toNat hecast
          rw [he]
          exact (hmem _ hj).2
        · have ha : 0 ≤ u () := by simpa using (hmem 0 (by omega)).1
          refine ⟨(u ()).toNat, (v ()).toNat, by omega, ?_⟩
          intro i hi
          have he : (u ()).toNat + i * (v ()).toNat = (u () + (i : ℤ) * v ()).toNat := by
            have hecast : (((u ()).toNat + i * (v ()).toNat : ℕ) : ℤ) =
                u () + (i : ℤ) * v () := by
              push_cast
              rw [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hdpos.le]
            simpa only [Int.toNat_natCast] using congrArg Int.toNat hecast
          rw [he]
          exact (hmem i hi).2
    have hscore : exp (-x) ≤ 𝔼 z ∈ B side, (f z-a)*(1:ℝ) := by
      have hhbox : (B side).Nonempty := ⟨0,(memb _ _).mpr (fun _ => ⟨le_rfl,by dsimp [side]; omega⟩)⟩
      simp only [mul_one,Finset.expect_sub_distrib,Finset.expect_const hhbox]
      have hsum : (𝔼 z ∈ B side, f z) = (V.card:ℝ)/N := by
        rw [expectFin]
        let e : ((i:Unit) → Fin (side i)) ≃ Fin N := Equiv.funUnique Unit (Fin N)
        rw [Fintype.expect_equiv e (fun t => f (fun i => ((t i).val:ℤ))) (fun j => if j.val ∈ V then (1:ℝ) else 0) (fun t => by simp [e,f])]
        rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin]
        let v0 := fun i : ℕ => if i ∈ V then (1:ℝ) else 0
        change (∑ i : Fin N, v0 i.val)/(N:ℝ) = _
        rw [Fin.sum_univ_eq_sum_range]; dsimp only [v0]
        have hfilter : (Finset.range N).filter (fun i => i ∈ V) = V := by ext i; simp only [Finset.mem_filter]; exact ⟨And.right,fun h => ⟨hsub h,h⟩⟩
        simp only [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,hfilter]
      linarith
    have w0 : W Unit 0 s x (fun _ => 1) := by
      refine ⟨Fin.elim0,(fun i => Fin.elim0 i),(fun _ => 1),0,?_,?_,?_,?_,?_,?_,LipschitzWith.const _,?_,?_⟩
      · intro i; exact Fin.elim0 i
      · intro i; exact Fin.elim0 i
      · simp
      · intro i; exact Fin.elim0 i
      · intro z; norm_num
      · intro z _ i; exact Fin.elim0 i
      · simp; linarith
      · intro v; simp
    have hp := power x a b D hx ha hab hb (raw hfirst) Unit (by simpa using (by linarith : (1:ℝ) ≤ x)) side
      (fun _ => by simpa only [side,add_comm x 2] using hsize) f hf 0 _ w0 hscore
    apply (qeq Unit side f (κ*b) D ((2+x)^E)).mp
    simpa only [κ,add_comm x 2,Nat.mul_zero,Nat.add_zero] using hp
  · intro G heq hG hcap hsecond N hpr hinj hcomp hsize f B0 S0 hf hfree hm
    have hc : x+U ≤ (2+x)^(E+1) := by
      have hbase : 1 ≤ x+2 := by linarith
      have hU : 1 ≤ U := one_le_pow₀ hbase
      rw [pow_succ,add_comm 2 x]; change x+U ≤ U*(x+2); nlinarith
    have hold := raw hfirst N hpr hinj hcomp
      (fun i => (exp_le_exp.mpr (by linarith : x ≤ (2+x)^(E+1))).trans (hsize i)) f ⟨hf,by intro u v hv; obtain ⟨i,hi⟩ := hfree u v hv; exact ⟨⟨i.val,by omega⟩,hi⟩⟩ hm
    obtain ⟨q,d,u,M,g,hq,hin,hlen,hd,hw,hsc⟩ := hold
    let A := fun (v : Fin n → ℤ) i => (u i:ℤ)+(q:ℤ)*v i
    let f' := fun v => f (A v)
    have hit {z} (hz : z ∈ B M) : A z ∈ B N := by
      apply (memb _ _).mpr; intro i
      obtain ⟨hz0,hzM⟩ := (memb _ _).mp hz i
      have h := hin i (z i).toNat (by omega)
      have hh : (u i:ℤ)+(q:ℤ)*((z i).toNat:ℕ) < (N i:ℤ) := by exact_mod_cast h
      rw [Int.toNat_of_nonneg hz0] at hh
      exact ⟨add_nonneg (Int.natCast_nonneg _) (mul_nonneg (Int.natCast_nonneg _) hz0),hh⟩
    have hf' : F M f' := by
      constructor
      · intro z hz; exact hf _ (hit hz)
      · intro v z hz
        have hstep : (fun i => (q:ℤ)*z i) ≠ 0 := by
          intro h; apply hz; funext i; exact (mul_eq_zero.mp (congrFun h i)).resolve_left (by exact_mod_cast hq.ne')
        obtain ⟨i,hi⟩ := hfree (A v) (fun i => (q:ℤ)*z i) hstep
        refine ⟨⟨i.val,by omega⟩,?_⟩
        rintro ⟨hx,hnz⟩; apply hi
        have eq : A v + (i.val:ℤ) • (fun i => (q:ℤ)*z i) = A (v + (i.val:ℤ) • z) := by
          funext j; simp only [A,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
        rw [eq]; exact ⟨hit hx,hnz⟩
    have hM i : exp U ≤ M i := by
      calc exp U = exp (-x)*exp (x+U) := by rw [←exp_add]; congr 1; ring
           _ ≤ exp (-x)*(N i:ℝ) := mul_le_mul_of_nonneg_left ((exp_le_exp.mpr hc).trans (hsize i)) (exp_pos _).le
           _ ≤ _ := hlen i
    have hpull : exp (-x) ≤ 𝔼 z ∈ B M, (f' z-b)*g (fun i => (z i:ℝ)) := by
      rw [expectFin]
      simp only [f',A,Nat.cast_add,Nat.cast_mul,Int.cast_natCast] at hsc ⊢
      convert hsc using 2
      congr 1
      exact Subsingleton.elim _ _
    have hbb : b ≤ G*b := by have h0 := (exp_pos _).le.trans (ha.trans hab); nlinarith
    letI : NeZero n := ⟨by dsimp [n]; positivity⟩
    have hnew := power x b (G*b) D hx (ha.trans hab) hbb hcap (raw hsecond) (Fin n) (by simpa using hn)
      M hM f' hf' d g hw hpull
    obtain ⟨r,e,v,L,h,hr,hrin,hrlen,heD,⟨w,P,φ,Lip,hwM,hwe,ht,hP,hφ,hz,hLip,hcost,hval⟩,hscore⟩ := hnew
    apply (qeq _ _ _ _ _ _).mp
    refine ⟨q*r,e,(fun i => u i+q*v i),L,h,Nat.mul_pos hq hr,?_,?_,by nlinarith,?_,?_⟩
    · intro i j hj; simpa only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc] using hin i _ (hrin i j hj)
    · intro i
      calc exp (-((2+x)^(E+1)))*(N i:ℝ) ≤ exp (-(x+U))*N i := by gcongr
           _ = exp (-U)*(exp (-x)*N i) := by rw [neg_add,exp_add]; ring
           _ ≤ exp (-U)*(M i:ℝ) := mul_le_mul_of_nonneg_left (hlen i) (exp_pos _).le
           _ ≤ _ := hrlen i
    · exact ⟨w,P,φ,Lip,hwM,hwe,ht,hP,hφ,hz,hLip,hcost.trans (by change U ≤ _; linarith),hval⟩
    · apply le_trans (show exp (-((2+x)^(E+1))) ≤ exp (-U) by apply exp_le_exp.mpr; linarith)
      simpa only [κ,f',A,Nat.cast_add,Nat.cast_mul,mul_add,mul_assoc,add_assoc] using hscore

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1
