import OMAStatements.S_mo_126036
import Mathlib

open OMA.S_mo_126036
open scoped BigOperators
namespace OMA.P_mo_126036

def enum {Γ : Type} [DecidableEq Γ] (g : FiniteGroup Γ) : Fintype Γ :=
  ⟨g.elems.toFinset, fun x => List.mem_toFinset.mpr (g.mem_elems x)⟩

lemma sum_enum {Γ L : Type} [DecidableEq Γ] [Field L] (g : FiniteGroup Γ) (f : Γ → L) :
    listSum (g.elems.map f) = @Finset.sum Γ L _ (enum g).elems f := by
  change listSum (g.elems.map f) = ∑ x ∈ g.elems.toFinset, f x
  generalize hl : g.elems = l
  have hn : l.Nodup := hl ▸ g.nodup_elems
  clear hl
  induction l with
  | nil => simp [listSum]
  | cons a l ih =>
    rw [List.nodup_cons] at hn
    have ha : a ∉ l.toFinset := by simpa using hn.1
    simp [List.toFinset_cons, Finset.sum_insert ha, listSum, ih hn.2]

lemma shift {Γ L : Type} [DecidableEq Γ] [Field L] (g : FiniteGroup Γ)
    (σ : Γ) (f : Γ → L) :
    letI := enum g
    (∑ τ, f (g.mul σ τ)) = ∑ τ, f τ := by
  letI := enum g
  apply Fintype.sum_bijective (g.mul σ)
  · constructor
    · intro x y h
      have h' := congrArg (g.mul (g.inv σ)) h
      simpa only [← g.mul_assoc, g.inv_mul_cancel, g.one_mul] using h'
    · intro x
      exact ⟨g.mul (g.inv σ) x, by rw [← g.mul_assoc, g.mul_inv_cancel, g.one_mul]⟩
  · intro; rfl

def actHom {Γ L : Type} [Field L] {g : FiniteGroup Γ} (F : GaloisFieldAction Γ L g)
    (σ : Γ) : L →+* L :=
  { toFun := F.act σ, map_one' := F.act_one_elem σ, map_mul' := F.act_mul σ,
    map_zero' := F.act_zero σ, map_add' := F.act_add σ }

lemma addH {Γ L : Type} [DecidableEq Γ] [Field L] (g : FiniteGroup Γ)
    (F : GaloisFieldAction Γ L g) (h : ∃ θ, listSum (g.elems.map (fun τ => F.act τ θ)) = 1) :
    TrivialH1 (addGalAction F) := by
  letI := enum g
  obtain ⟨θ,hθ⟩ := h
  rw [sum_enum] at hθ
  change (∑ τ, F.act τ θ) = 1 at hθ
  intro c hc
  change ∀ σ τ, c (g.mul σ τ) = c σ + F.act σ (c τ) at hc
  let s := ∑ τ, c τ * F.act τ θ
  refine ⟨-s, fun σ => ?_⟩
  change c σ = -(-s) + F.act σ (-s)
  have hs : (actHom F σ) s = s - c σ := by
    simp only [s, map_sum, map_mul]
    change (∑ τ, F.act σ (c τ) * F.act σ (F.act τ θ)) = s - c σ
    simp_rw [← F.act_mul_group, show ∀ τ, F.act σ (c τ) = c (g.mul σ τ) - c σ from fun τ => by rw [hc σ τ]; ring, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [shift g σ (fun τ => c τ * F.act τ θ), shift g σ (fun τ => F.act τ θ), hθ, mul_one]
  change c σ = -(-s) + (actHom F σ) (-s)
  rw [map_neg, hs]; ring

lemma mulH {Γ L : Type} [DecidableEq Γ] [Field L] (g : FiniteGroup Γ)
    (F : GaloisFieldAction Γ L g) (c : Γ → {x : L // x ≠ 0})
    (hc : IsOneCocycle (unitGalAction F) c)
    (h : ∃ θ, listSum (g.elems.map (fun τ => (c τ).1 * F.act τ θ)) ≠ 0) :
    IsOneCoboundary (unitGalAction F) c := by
  letI := enum g
  obtain ⟨θ,hθ⟩ := h
  rw [sum_enum] at hθ
  let s := ∑ τ, (c τ).1 * F.act τ θ
  have eqc (σ τ : Γ) : (c (g.mul σ τ)).1 = (c σ).1 * F.act σ (c τ).1 :=
    congrArg Subtype.val (hc σ τ)
  refine ⟨⟨s⁻¹, inv_ne_zero hθ⟩, fun σ => Subtype.ext ?_⟩
  change (c σ).1 = (s⁻¹)⁻¹ * (actHom F σ) s⁻¹
  have hs : (c σ).1 * (actHom F σ) s = s := by
    simp only [s, map_sum, map_mul, Finset.mul_sum]
    change (∑ τ, (c σ).1 * (F.act σ (c τ).1 * F.act σ (F.act τ θ))) = s
    simp_rw [← mul_assoc, ← eqc, ← F.act_mul_group]
    exact shift g σ (fun τ => (c τ).1 * F.act τ θ)
  rw [inv_inv, map_inv₀]
  exact (eq_mul_inv_iff_mul_eq₀ ((map_ne_zero (actHom F σ)).mpr (show s ≠ 0 from hθ))).mpr hs

def grp {Γ G : Type} {g : FiniteGroup Γ} (A : GalAction Γ G g) : Group G :=
  { mul := A.mul, one := A.one, inv := A.inv, mul_assoc := A.mul_assoc,
    one_mul := A.one_mul, mul_one := A.mul_one, inv_mul_cancel := A.inv_mul_cancel }

lemma sesH {Γ N E Q : Type} {g : FiniteGroup Γ} (AN : GalAction Γ N g)
    (AE : GalAction Γ E g) (AQ : GalAction Γ Q g) (S : GalSES AN AE AQ)
    (hn : TrivialH1 AN) (hq : TrivialH1 AQ) : TrivialH1 AE := by
  letI := grp AN
  letI := grp AE
  letI := grp AQ
  let i : N →* E := {
    toFun := S.incl
    map_mul' := S.incl_mul
    map_one' := by
      have h := S.incl_mul AN.one AN.one
      rw [AN.one_mul] at h
      change S.incl 1 = S.incl 1 * S.incl 1 at h
      exact (mul_left_cancel (show S.incl 1 * 1 = S.incl 1 * S.incl 1 by simpa using h)).symm
    }
  let p : E →* Q := {
    toFun := S.proj
    map_mul' := S.proj_mul
    map_one' := by
      have h := S.proj_mul AE.one AE.one
      rw [AE.one_mul] at h
      change S.proj 1 = S.proj 1 * S.proj 1 at h
      exact (mul_left_cancel (show S.proj 1 * 1 = S.proj 1 * S.proj 1 by simpa using h)).symm
    }
  let a (σ : Γ) : E →* E := ⟨⟨AE.act σ, AE.act_one_elem σ⟩, AE.act_mul_elem σ⟩
  intro c hc
  change ∀ σ τ, c (g.mul σ τ) = c σ * a σ (c τ) at hc
  obtain ⟨q,hq⟩ := hq (fun σ => p (c σ)) (fun σ τ => by
    change p (c (g.mul σ τ)) = p (c σ) * AQ.act σ (p (c τ))
    rw [hc, map_mul]; congr 1; exact S.proj_act σ _)
  obtain ⟨b,hb⟩ := S.proj_surj q
  change p b = q at hb
  let d (σ : Γ) := b * c σ * (a σ b)⁻¹
  have hd (σ : Γ) : p (d σ) = 1 := by
    change ∀ τ, p (c τ) = q⁻¹ * AQ.act τ q at hq
    simp only [d, map_mul, map_inv, hq, show p (a σ b) = AQ.act σ (p b) from S.proj_act σ b, hb]
    group
  classical
  choose n hn' using fun σ => (S.exact (d σ)).mp (hd σ)
  have hi (σ : Γ) : i (n σ) = d σ := hn' σ
  obtain ⟨z,hz⟩ := hn n (fun σ τ => by
    apply S.incl_inj
    change i (n (g.mul σ τ)) = i (n σ * AN.act σ (n τ))
    rw [map_mul, show i (AN.act σ (n τ)) = a σ (i (n τ)) from S.incl_act σ _, hi, hi, hi]
    simp only [d, hc, map_mul, map_inv, show a (g.mul σ τ) b = a σ (a τ b) from AE.act_mul_group σ τ b]
    group)
  refine ⟨i z * b, fun σ => ?_⟩
  have hh := congrArg i (hz σ)
  change i (n σ) = i (z⁻¹ * AN.act σ z) at hh
  rw [hi, map_mul, map_inv, show i (AN.act σ z) = a σ (i z) from S.incl_act σ z] at hh
  change c σ = (i z * b)⁻¹ * a σ (i z * b)
  calc
    c σ = b⁻¹ * d σ * a σ b := by dsimp [d]; group
    _ = (i z * b)⁻¹ * a σ (i z * b) := by rw [hh, map_mul, mul_inv_rev]; group

lemma dot {r : Nat} (u v : Fin r → Int) : vecDot u v = ∑ j, u j * v j := by
  induction r with
  | zero => simp [vecDot]
  | succ r ih => rw [vecDot, Fin.sum_univ_succ, ih]

lemma lc {r : Nat} (u v : Fin r → Int) : linComb u v = ∑ j, u j * v j := by
  induction r with
  | zero => simp [linComb]
  | succ r ih => rw [linComb, Fin.sum_univ_succ, ih]

noncomputable def polynomial {F : Type} [Field F] : List F → Polynomial F
  | [] => 0
  | a :: p => Polynomial.C a + Polynomial.X * polynomial p

lemma coeff {F : Type} [Field F] (p : List F) (n : Nat) :
    (polynomial p).coeff n = polyCoeff p n := by
  induction p generalizing n with
  | nil => simp [polynomial, polyCoeff]
  | cons a p ih => cases n <;> simp [polynomial, polyCoeff, Polynomial.coeff_X_mul, ih]

lemma padd {F : Type} [Field F] (p q : List F) :
    polynomial (polyAdd p q) = polynomial p + polynomial q := by
  induction p generalizing q with
  | nil => simp [polyAdd, polynomial]
  | cons a p ih => cases q <;> simp [polyAdd, polynomial, ih, mul_add] <;> ring

lemma psmul {F : Type} [Field F] (a : F) (p : List F) :
    polynomial (polySmul a p) = Polynomial.C a * polynomial p := by
  induction p with
  | nil => simp [polySmul, polynomial]
  | cons b p ih => simp [polySmul, polynomial, ih] ; ring

lemma pmul {F : Type} [Field F] (p q : List F) :
    polynomial (polyMul p q) = polynomial p * polynomial q := by
  induction p with
  | nil => simp [polyMul, polynomial]
  | cons a p ih => simp [polyMul, padd, psmul, polynomial, ih] ; ring

lemma degMap {F : Type} [Field F] (I : FieldInvolution F) (p : List F)
    (hp : polynomial p ≠ 0) :
    polynomial (polyMap I.σ p) ≠ 0 ∧
      (polynomial (polyMap I.σ p)).natTrailingDegree = (polynomial p).natTrailingDegree := by
  have h (n : Nat) : polyCoeff (polyMap I.σ p) n = I.σ (polyCoeff p n) := by
    clear hp
    induction p generalizing n with
    | nil => simp [polyMap, polyCoeff, I.map_zero]
    | cons a p ih => cases n <;> simp [polyMap, polyCoeff, ih]
  have nz (n : Nat) : (polynomial (polyMap I.σ p)).coeff n ≠ 0 ↔ (polynomial p).coeff n ≠ 0 := by
    rw [coeff, coeff, h]
    constructor
    · intro h e; rw [e, I.map_zero] at h; exact h rfl
    · intro h e; apply h; have := congrArg I.σ e; simpa [I.invol, I.map_zero] using this
  have hm := (nz (polynomial p).natTrailingDegree).mpr (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hp)
  have hn : polynomial (polyMap I.σ p) ≠ 0 := by
    intro e; simp [e] at hm
  refine ⟨hn, le_antisymm (Polynomial.natTrailingDegree_le_of_ne_zero ((nz _).mpr (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hp))) ?_⟩
  exact Polynomial.natTrailingDegree_le_of_ne_zero ((nz _).mp (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hn))

end OMA.P_mo_126036

open OMA.P_mo_126036

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_126036.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro Γ L _ _ g F h
    have ha := addH g F h
    refine ⟨ha, fun _ _ _ => sesH, ?_⟩
    intro U AU hu
    induction hu with
    | base A htriv => exact fun c _ => ⟨A.one, fun σ => (htriv _).trans (htriv _).symm⟩
    | step S _ ih => exact sesH _ _ _ S ih ha
  · intro Γ L _ _ g F c hc h; exact mulH g F c hc h
  · intro D h k
    have hs (x : D.H1XG) := D.exactX x (h _)
    refine ⟨hs, fun x => ?_⟩
    obtain ⟨y,rfl⟩ := hs x
    rw [D.comm, k (D.restG y), D.piK_base]
  · intro r m Ψ
    let root (i : Fin m) : Fin (r+m) → Int := Fin.addCases (Ψ.roots i) (fun _ => 0)
    let coroot (i : Fin m) : Fin (r+m) → Int := Fin.addCases (Ψ.coroots i) (fun j => if i = j then 1 else 0)
    have hd (i j : Fin m) : vecDot (root i) (coroot j) = vecDot (Ψ.roots i) (Ψ.coroots j) := by
      simp [dot, Fin.sum_univ_add, root, coroot]
    refine ⟨⟨root, coroot, fun i => (hd i i).trans (Ψ.cartan_two i)⟩,
      fun w j => w (Fin.castAdd m j), fun t => Fin.addCases (fun _ => 0) t, ?_, ?_, ?_, ?_, ?_, hd, ?_⟩
    · intro v; exact ⟨Fin.addCases v (fun _ => 0), by funext j; simp⟩
    · intro t1 t2 h; funext j; simpa using congrFun h (Fin.natAdd r j)
    · intro w; constructor
      · intro h; refine ⟨fun j => w (Fin.natAdd r j), ?_⟩
        funext j; refine Fin.addCases ?_ ?_ j
        · intro i; simpa using (h i).symm
        · intro i; simp
      · rintro ⟨t,rfl⟩ j; simp
    · intro i; funext j; simp [coroot]
    · intro i t; simp [dot, Fin.sum_univ_add, root]
    · intro v k hk ⟨c,hc⟩
      have hlast (j : Fin m) : k * v (Fin.natAdd r j) = c j := by
        simpa [lc, coroot, mul_ite] using hc (Fin.natAdd r j)
      refine ⟨fun j => v (Fin.natAdd r j), fun j => ?_⟩
      apply mul_left_cancel₀ hk
      change k * v j = k * linComb (fun i => v (Fin.natAdd r i)) (fun i => coroot i j)
      rw [show k * v j = linComb c (fun i => coroot i j) from hc j, lc, lc, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← hlast i, mul_assoc]
  · intro F _ _ I
    constructor
    · simp [IsRatInvariant, polyMap, I.map_zero, I.map_one, ratEquiv, polyEquiv]
    · rintro ⟨p,q,hp,hq,h⟩
      have nz (p : List F) (h : ¬ polyEquiv p []) : polynomial p ≠ 0 := by
        intro e; apply h; intro n; rw [← coeff, e]; rfl
      have hp' := nz p hp
      have hq' := nz q hq
      obtain ⟨hpM,dp⟩ := degMap I p hp'
      obtain ⟨hqM,dq⟩ := degMap I q hq'
      have he : polynomial ([0,1] : List F) * (polynomial q * polynomial (polyMap I.σ q)) =
          (polynomial p * polynomial (polyMap I.σ p)) * polynomial ([1] : List F) := by
        simp only [← pmul]
        ext n
        simp only [coeff]
        exact h n
      simp only [polynomial, Polynomial.C_0, zero_add, Polynomial.C_1, mul_zero, add_zero, mul_one] at he
      have he' := congrArg Polynomial.natTrailingDegree he
      rw [Polynomial.natTrailingDegree_mul Polynomial.X_ne_zero (mul_ne_zero hq' hqM),
        Polynomial.natTrailingDegree_X, Polynomial.natTrailingDegree_mul hq' hqM,
        Polynomial.natTrailingDegree_mul hp' hpM, dp, dq] at he'
      omega
