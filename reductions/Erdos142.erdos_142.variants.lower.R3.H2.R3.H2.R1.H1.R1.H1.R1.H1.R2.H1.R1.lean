import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2
import Mathlib

/-! The native prime-box input and its gain and interval consequences for the
maximizing-set patch. All prime boxes have (s+1)(s+3) coordinates. The last
slice has one coordinate. OpenAI supplied the progression proof at
3344da59991ed94f9ba711217b29c1d760badfa6. Thomas Fredrickson with Codex ported
and specialized the argument. The original R3 reduction is by @mucoucah. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1
open Real Erdos142 Filter Set MvPolynomial
open scoped BigOperators NNReal Classical

/-- Initial gain on boxes of distinct, comparable primes. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k →
  let s := k-2
  let n := (s+1)*(s+3)
  let Q := fun (I : Type) [Fintype I] (x b : ℝ) (N : I → ℕ) (f : (I → ℤ) → ℝ) (D : ℕ) =>
    ∃ (q d : ℕ) (M u : I → ℕ) (w : Fin d → ℕ)
      (P : (i : Fin d) → MvPolynomial (I ⊕ Fin i.val) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
    0 < q ∧ (∀ i j, j < M i → u i+q*j < N i) ∧ (∀ i, exp (-x)*N i ≤ M i) ∧ d ≤ D ∧
    Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ s) ∧ (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight
      (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
    (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧ (∀ z, φ z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L φ ∧
    d+log (1+(L:ℝ)) ≤ x ∧ exp (-x) ≤ 𝔼 t : (i : I) → Fin (M i),
      (f (fun i => (u i+q*(t i).val : ℕ)) - b)*∑' z : Fin d → ℤ, φ (fun i => (z i:ℝ)-aeval
        (Sum.elim (fun j => ((t j).val:ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le):ℝ))) (P i))
  let P := fun (x a b : ℝ) (D : ℕ) =>
    ∀ (N : Fin n → ℕ), (∀ i, (N i).Prime) → Function.Injective N → (∀ i j, N i ≤ 2^(n+1)*N j) → (∀ i, exp x ≤ N i) → ∀ f : (Fin n → ℤ) → ℝ,
    let B := Fintype.piFinset fun i => Finset.Ico (0:ℤ) (N i)
    let S := {z | z ∈ B ∧ f z ≠ 0}
    (∀ z ∈ B, f z ∈ Icc 0 1) → (∀ u v : Fin n → ℤ, v ≠ 0 → ∃ i : Fin k, u+(i.val:ℤ) • v ∉ S) →
    a ≤ 𝔼 z ∈ B, f z → Q (Fin n) x b N f D
  ∃ (C : ℕ) (H : ℝ), 2 ≤ C ∧ 1 < H ∧ ∀ p ≥ (2:ℝ), ∀ a ≥ exp (-p),
    P ((p+2)^(C+1)) a (H*a) ⌊(p+2)^C⌋₊

/-- Relative power supplies both the gain update and the final interval slice. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k →
  let s := k-2
  let n := (s+1)*(s+3)
  let Q := fun (I : Type) [Fintype I] (x b : ℝ) (N : I → ℕ) (f : (I → ℤ) → ℝ) (D : ℕ) =>
    ∃ (q d : ℕ) (M u : I → ℕ) (w : Fin d → ℕ)
      (P : (i : Fin d) → MvPolynomial (I ⊕ Fin i.val) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
    0 < q ∧ (∀ i j, j < M i → u i+q*j < N i) ∧ (∀ i, exp (-x)*N i ≤ M i) ∧ d ≤ D ∧
    Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ s) ∧ (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight
      (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
    (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧ (∀ z, φ z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L φ ∧
    d+log (1+(L:ℝ)) ≤ x ∧ exp (-x) ≤ 𝔼 t : (i : I) → Fin (M i),
      (f (fun i => (u i+q*(t i).val : ℕ)) - b)*∑' z : Fin d → ℤ, φ (fun i => (z i:ℝ)-aeval
        (Sum.elim (fun j => ((t j).val:ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le):ℝ))) (P i))
  let P := fun (x a b : ℝ) (D : ℕ) =>
    ∀ (N : Fin n → ℕ), (∀ i, (N i).Prime) → Function.Injective N → (∀ i j, N i ≤ 2^(n+1)*N j) → (∀ i, exp x ≤ N i) → ∀ f : (Fin n → ℤ) → ℝ,
    let B := Fintype.piFinset fun i => Finset.Ico (0:ℤ) (N i)
    let S := {z | z ∈ B ∧ f z ≠ 0}
    (∀ z ∈ B, f z ∈ Icc 0 1) → (∀ u v : Fin n → ℤ, v ≠ 0 → ∃ i : Fin k, u+(i.val:ℤ) • v ∉ S) →
    a ≤ 𝔼 z ∈ B, f z → Q (Fin n) x b N f D
  ∀ H > (1:ℝ), ∃ (κ : ℝ) (E : ℕ), 0 < κ ∧ κ < 1 ∧ 1 ≤ κ^2*H ∧ 2 ≤ E ∧
  ∀ (x a b : ℝ) (D : ℕ), 2 ≤ x → (n:ℝ) ≤ x → exp (-x) ≤ a → a ≤ b → b ≤ 1 → P x a b D →
    (∀ (N : ℕ) (V : Finset ℕ), 1 < N → V.Nonempty → V ⊆ Finset.range N →
      (¬ ∃ u q : ℕ, 0 < q ∧ ∀ i < k, u+i*q ∈ V) → (V.card:ℝ)/N = 2*a → exp ((2+x)^E) ≤ N →
      Q Unit ((2+x)^E) (κ*b) (fun _ => N) (fun t => if (t ()).toNat ∈ V then 1 else 0) D) ∧
    (∀ G : ℝ, b = G*a → 1 ≤ G → G*b ≤ 1 → P x b (G*b) D →
      P ((2+x)^(E+1)) a (κ*G*b) ((s+1)*D))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2.H1 := by
  classical
  intro seed relative k hk s n patch
  let Q := fun (I : Type) [Fintype I] (x b : ℝ) (N : I → ℕ) (f : (I → ℤ) → ℝ) (D : ℕ) =>
    ∃ (q d : ℕ) (M u : I → ℕ) (w : Fin d → ℕ)
      (P : (i : Fin d) → MvPolynomial (I ⊕ Fin i.val) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
    0 < q ∧ (∀ i j, j < M i → u i+q*j < N i) ∧ (∀ i, exp (-x)*N i ≤ M i) ∧ d ≤ D ∧
    Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ s) ∧ (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight
      (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
    (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧ (∀ z, φ z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L φ ∧
    d+log (1+(L:ℝ)) ≤ x ∧ exp (-x) ≤ 𝔼 t : (i : I) → Fin (M i),
      (f (fun i => (u i+q*(t i).val : ℕ)) - b)*∑' z : Fin d → ℤ, φ (fun i => (z i:ℝ)-aeval
        (Sum.elim (fun j => ((t j).val:ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le):ℝ))) (P i))
  let P := fun (x a b : ℝ) (D : ℕ) =>
    ∀ (N : Fin n → ℕ), (∀ i, (N i).Prime) → Function.Injective N → (∀ i j, N i ≤ 2^(n+1)*N j) → (∀ i, exp x ≤ N i) → ∀ f : (Fin n → ℤ) → ℝ,
    let B := Fintype.piFinset fun i => Finset.Ico (0:ℤ) (N i)
    let S := {z | z ∈ B ∧ f z ≠ 0}
    (∀ z ∈ B, f z ∈ Icc 0 1) → (∀ u v : Fin n → ℤ, v ≠ 0 → ∃ i : Fin k, u+(i.val:ℤ) • v ∉ S) →
    a ≤ 𝔼 z ∈ B, f z → Q (Fin n) x b N f D

  obtain ⟨C,H,hC,hH,initial⟩ := seed k hk
  obtain ⟨κ,E,hκ,hκ1,hκH,hE,power⟩ := relative k hk H hH
  refine ⟨C,E,κ,H,by omega,hE,hκ,hκ1,hH,hκH,?_⟩
  intro p j N V hp hn hN hne hsub hmax hfree α G x U hα hlow hsize
  let X : ℕ → ℝ := Nat.rec ((2+p)^(C+1)) (fun _ y => (2+y)^(E+1))
  let g : ℕ → ℝ := Nat.rec H (fun _ y => κ*y^2)
  let D := fun i : ℕ => (s+1)^i * ⌊(p+2)^C⌋₊
  have hX (i : ℕ) : p ≤ X i := by
    induction i with
    | zero =>
      change p ≤ (2+p)^(C+1)
      have h := pow_le_pow_right₀ (by linarith : 1 ≤ 2+p) (by omega : 1 ≤ C+1)
      rw [pow_one] at h; linarith
    | succ i ih =>
      change p ≤ (2+X i)^(E+1)
      have h := pow_le_pow_right₀ (by linarith : 1 ≤ 2+X i) (by omega : 1 ≤ E+1)
      rw [pow_one] at h; linarith
  have hg (i : ℕ) : 1 < g i ∧ 1 ≤ κ^2*g i := by
    induction i with
    | zero => exact ⟨hH,hκH⟩
    | succ i ih =>
      have hpos : 0 < g i := by linarith [ih.1]
      have hkk : κ^2 < κ := by nlinarith
      have hh := (ih.2.trans_lt (mul_lt_mul_of_pos_right hkk hpos))
      have hl := mul_lt_mul_of_pos_right hh hpos
      have hinc : g i ≤ g (i+1) := by change g i ≤ κ*(g i)^2; nlinarith
      exact ⟨ih.1.trans_le hinc,ih.2.trans (mul_le_mul_of_nonneg_left hinc (sq_nonneg κ))⟩
  have hclosed (i : ℕ) : g i = κ⁻¹*(κ*H)^(2^i) := by
    induction i with
    | zero => change H = _; simp [hκ.ne']
    | succ i ih =>
      change κ*(g i)^2 = _
      rw [ih,show 2^(i+1) = 2^i*2 by rw [pow_succ],pow_mul]
      field_simp
  have family (i : ℕ) : ∀ a : ℝ, exp (-p) ≤ a → (g i)^2*a ≤ 1 → P (X i) a (g i*a) (D i) := by
    induction i with
    | zero =>
      intro a ha _
      change P ((2+p)^(C+1)) a (H*a) (D 0)
      have hD : D 0 = ⌊(p+2)^C⌋₊ := by simp [D]
      rw [add_comm (2:ℝ) p,hD]
      exact initial p hp a ha
    | succ i ih =>
      intro a ha hlow
      have ha0 : 0 ≤ a := (exp_pos _).le.trans ha
      have hG := (hg i).1.le
      have hG0 : 0 ≤ g i := le_trans zero_le_one hG
      have hr : 1 ≤ κ^2*g i := (hg i).2
      have hsucc : g (i+1) = κ*(g i)^2 := rfl
      have hh : (g i)^3 ≤ (g (i+1))^2 := by
        rw [hsucc]
        nlinarith only [mul_le_mul_of_nonneg_right hr (pow_nonneg hG0 3)]
      have hh₂ : (g i)^2 ≤ (g i)^3 := by
        calc
          _ = (g i)^2*1 := (mul_one _).symm
          _ ≤ (g i)^2*g i := mul_le_mul_of_nonneg_left hG (sq_nonneg (g i))
          _ = _ := (pow_succ _ 2).symm
      have hlow₂ := (mul_le_mul_of_nonneg_right (hh₂.trans hh) ha0).trans hlow
      have hlow₃ := (mul_le_mul_of_nonneg_right hh ha0).trans hlow
      have hmean : a ≤ g i*a := le_mul_of_one_le_left ha0 hG
      have hraw : g i*a ≤ (g i)^2*a := by gcongr; nlinarith [mul_le_mul_of_nonneg_right hG hG0]
      have hfirst := ih a ha hlow₂
      have hsecond := ih (g i*a) (ha.trans hmean) (by nlinarith only [hlow₃])
      have pass := (power (X i) a (g i*a) (D i) (hp.trans (hX i)) (hn.trans (hX i))
        ((exp_le_exp.mpr (neg_le_neg (hX i))).trans ha) hmean (hraw.trans hlow₂) hfirst).2
        (g i) rfl hG (by nlinarith only [hlow₂]) hsecond
      change P ((2+X i)^(E+1)) a (κ*(g i)^2*a) (D (i+1))
      have hD : D (i+1) = (s+1)*D i := by dsimp [D]; ring
      have ht : κ*g i*(g i*a) = κ*(g i)^2*a := by ring
      simpa only [hD,ht] using pass
  have hGj : g j = G := hclosed j
  have ha0 : 0 ≤ exp (-p) := (exp_pos _).le
  have hLa : exp (-p) ≤ g j*exp (-p) := le_mul_of_one_le_left ha0 (hg j).1.le
  have hLb : g j*exp (-p) ≤ 1 := by
    apply le_trans _ (hGj ▸ hlow : (g j)^2*exp (-p) ≤ 1)
    apply mul_le_mul_of_nonneg_right _ ha0
    nlinarith [(hg j).1]
  have ha := family j (exp (-p)) le_rfl (hGj ▸ hlow)
  have final := (power (X j) (exp (-p)) (g j*exp (-p)) (D j) (hp.trans (hX j))
    (hn.trans (hX j)) (exp_le_exp.mpr (neg_le_neg (hX j))) hLa hLb ha).1
    N V hN hne hsub hfree (by rw [hα]; dsimp [α]; ring) hsize
  obtain ⟨q,d,M,u,w,F,φ,L,hq,hin,hM,hd,hw,hwi,hdeg,hφ,hsupp,hlip,hcx,hscore⟩ := final
  let T := M ()
  let a := u ()
  let val := fun n : ℕ => ∑' z : Fin d → ℤ, φ (fun i => (z i:ℝ)-aeval
    (Sum.elim (fun _ : Unit => (n:ℝ)) (fun t : Fin i.val => (z (t.castLE i.isLt.le):ℝ))) (F i))
  have hcost : (L:ℝ)+1 ≤ exp U := by
    have hl : log (1+(L:ℝ)) ≤ U := by change (d:ℝ)+log (1+(L:ℝ)) ≤ U at hcx; linarith [Nat.cast_nonneg (α:=ℝ) d]
    calc
      _ = 1+(L:ℝ) := by ring
      _ = exp (log (1+(L:ℝ))) := (exp_log (by positivity)).symm
      _ ≤ _ := exp_le_exp.mpr hl
  have hlen : log N-U ≤ log T := by
    have h := log_le_log (mul_pos (exp_pos (-U)) (by exact_mod_cast (show 0<N by omega))) (hM ())
    rw [log_mul (exp_pos _).ne' (by positivity : (N:ℝ) ≠ 0),log_exp] at h
    linarith only [h]
  refine ⟨d,T,a,q,val,⟨w,F,φ,L,hw,hwi,hdeg,hφ,hsupp,hlip,hcost,fun _ => rfl⟩,hq,hin (),hd,hlen,?_⟩
  have hval : κ*(g j*exp (-p)) = (κ*H)^(2^j)/2*α := by
    rw [hGj,hα]; dsimp only [G]
    calc
      _ = (κ*κ⁻¹)*((κ*H)^(2^j)/2*α) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hκ.ne',one_mul]
  rw [hval] at hscore
  apply hscore.trans_eq
  let : DecidableEq Unit := Classical.decEq _
  apply Fintype.expect_equiv (Equiv.piUnique (fun i => Fin (M i)))
  intro i
  simp only [Int.toNat_natCast,Equiv.piUnique_apply]
  congr 2

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1
