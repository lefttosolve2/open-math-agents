import OMAReductions.R_arxiv_2610_38819_R1
import Mathlib

/-!
# Burnside's theorem on transitive permutation groups of prime degree

This proves H1 of @RiverMint78's reduction of the Kantor conjecture,
stated in OMA by @kumagi. The finite-field rigidity argument follows
Peter Müller, *Permutation groups of prime degree, a quick proof of
Burnside's theorem*, https://arxiv.org/abs/math/0310200 (Proposition 1).
-/

open Finset Polynomial

namespace KantorPrimeDegree

variable {p : ℕ} [Fact p.Prime]

private def moment (U : Finset (ZMod p)) (k : ℕ) : ZMod p :=
  ∑ u : U, (u : ZMod p) ^ k

/-- A Vandermonde system forces some positive power sum through the cardinality to be nonzero. -/
private theorem exists_moment {U : Finset (ZMod p)} (hU : U.Nonempty) (hz : 0 ∉ U) :
    ∃ k, 0 < k ∧ k ≤ U.card ∧ moment U k ≠ 0 := by
  classical
  by_contra! h
  let e := U.equivFin.symm
  let a : Fin U.card → ZMod p := fun i => (e i).val
  have inj : Function.Injective a := Subtype.val_injective.comp e.injective
  have annihilate (i : Fin U.card) : ∑ j, a j * a j ^ (i : ℕ) = 0 := by
    simp_rw [mul_comm (a _) (_ ^ _), ← pow_succ]
    have he := e.sum_comp (fun u : U => u.val ^ (i.val + 1))
    exact he.trans (h _ (by omega) (by omega))
  have allZero : a = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero inj annihilate
  obtain ⟨u, hu⟩ := hU
  have ha := congrFun allZero (e.symm ⟨u, hu⟩)
  change (e (e.symm ⟨u, hu⟩)).val = 0 at ha
  have : u = 0 := by simpa using ha
  exact hz (this ▸ hu)

/-- The sum of translates minus the unshifted terms, in Hasse derivatives. -/
private noncomputable def diff (U : Finset (ZMod p)) (D : ℕ) (q : (ZMod p)[X]) :
    (ZMod p)[X] :=
  ∑ j ∈ range D, C (moment U (j+1)) * hasseDeriv (j+1) q

private theorem diff_eval (U : Finset (ZMod p)) (D : ℕ) (q : (ZMod p)[X])
    (hd : q.natDegree ≤ D) (x : ZMod p) :
    (diff U D q).eval x + (U.card : ZMod p) * q.eval x = ∑ u : U, q.eval (x + u.val) := by
  classical
  have expansion (u : U) : q.eval (x + u.val) =
      ∑ j ∈ range (D+1), (hasseDeriv j q).eval x * u.val ^ j := by
    rw [add_comm x, ← taylor_eval x q u.val]
    rw [eval_eq_sum_range' (p := taylor x q) (n := D+1) (by rw [natDegree_taylor]; omega)]
    simp only [taylor_coeff]
  simp_rw [expansion]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  change _ = ∑ j ∈ range (D+1), (hasseDeriv j q).eval x * moment U j
  rw [Finset.sum_range_succ']
  simp [diff, eval_finsetSum, moment, mul_comm]

private theorem diff_natDegree_le (U : Finset (ZMod p)) (D : ℕ) (q : (ZMod p)[X]) :
    (diff U D q).natDegree ≤ q.natDegree := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_C_mul_le ..).trans ((natDegree_hasseDeriv_le q (j+1)).trans (Nat.sub_le ..))


private theorem diff_first_coeff {U : Finset (ZMod p)} {r : ℕ} (hr : 0 < r)
    (lower : ∀ i, 0 < i → i < r → moment U i = 0) (q : (ZMod p)[X])
    (bound : r ≤ q.natDegree) :
    (diff U q.natDegree q).coeff (q.natDegree-r) =
      moment U r * ((q.natDegree.choose r : ℕ) : ZMod p) * q.leadingCoeff := by
  classical
  simp only [diff, finsetSum_coeff, coeff_C_mul, hasseDeriv_coeff]
  rw [Finset.sum_eq_single (r-1)]
  · simp only [Nat.sub_add_cancel hr, Nat.sub_add_cancel bound, leadingCoeff, mul_assoc]
  · intro j hj hjr
    by_cases h : j+1 < r
    · simp [lower _ (by omega) h]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < q.natDegree - r + (j+1))]
      ring
  · intro h
    exact False.elim (h (mem_range.mpr (by omega)))

private theorem preserved_powers {U : Finset (ZMod p)} (π : Equiv.Perm (ZMod p))
    (hinv : ∀ x y, x-y ∈ U ↔ π x - π y ∈ U) (x : ZMod p) (w : ℕ) :
    (∑ u : U, π (x + u.val) ^ w) = ∑ u : U, (π x + u.val) ^ w := by
  classical
  let h (u : U) : U := ⟨π (x+u.val) - π x,
    (hinv _ _).mp (by simpa only [add_sub_cancel_left] using u.property)⟩
  have inj : Function.Injective h := by
    intro u v huv
    have eq := congrArg Subtype.val huv
    apply Subtype.ext
    exact add_left_cancel (π.injective (sub_left_inj.mp eq))
  let e : U ≃ U := Equiv.ofBijective h ((Finite.injective_iff_bijective).mp inj)
  convert e.sum_comp (fun u : U => (π x + u.val) ^ w) using 1
  apply Finset.sum_congr rfl
  intro u _
  change π (x + u.val) ^ w = (π x + (π (x + u.val) - π x)) ^ w
  ring

private theorem commute {U : Finset (ZMod p)} {f : (ZMod p)[X]}
    (π : Equiv.Perm (ZMod p)) (he : ∀ x, f.eval x = π x)
    (hinv : ∀ x y, x-y ∈ U ↔ π x - π y ∈ U)
    {w : ℕ} (hlt : f.natDegree * w < p) :
    diff U (f^w).natDegree (f^w) = (diff U w (X^w)).comp f := by
  classical
  apply Polynomial.eq_of_degrees_lt_of_eval_finset_eq (Finset.univ : Finset (ZMod p))
  · rw [card_univ, ZMod.card]
    refine degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr ?_)
    exact (diff_natDegree_le ..).trans_lt (by simpa [natDegree_pow, Nat.mul_comm] using hlt)
  · rw [card_univ, ZMod.card]
    refine degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr ?_)
    refine natDegree_comp_le.trans_lt ((Nat.mul_le_mul_right _ (diff_natDegree_le ..)).trans_lt ?_)
    simpa [Nat.mul_comm, natDegree_X_pow] using hlt
  · intro x _
    rw [eval_comp]
    have L := diff_eval U (f^w).natDegree (f^w) le_rfl x
    have R := diff_eval U w (X^w) (by simp) (π x)
    simp only [eval_pow, he, eval_X] at L R ⊢
    exact add_right_cancel (L.trans ((preserved_powers π hinv x w).trans R.symm))

private theorem high_composed_coeff {U : Finset (ZMod p)} {r : ℕ} (_hr : 0 < r)
    (lower : ∀ i, 0 < i → i < r → moment U i = 0) (f : (ZMod p)[X])
    (hn : 1 < f.natDegree) (w : ℕ) (hwr : r ≤ w*f.natDegree) :
    ((diff U w (X ^ w)).comp f).coeff (w*f.natDegree-r) = 0 := by
  classical
  simp only [diff, Polynomial.sum_comp, mul_comp, C_comp, finsetSum_coeff, coeff_C_mul]
  apply Finset.sum_eq_zero
  intro j hj
  by_cases h : j+1 < r
  · simp [lower _ (by omega) h]
  · apply mul_eq_zero_of_right
    apply coeff_eq_zero_of_natDegree_lt
    refine natDegree_comp_le.trans_lt (lt_of_le_of_lt (Nat.mul_le_mul_right _ (natDegree_hasseDeriv_le ..)) ?_)
    simp only [natDegree_X_pow]
    have hle : j+1 ≤ w := Finset.mem_range.mp hj
    have split : (w-(j+1))*f.natDegree+(j+1)*f.natDegree = w*f.natDegree := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hle]
    have more : r < (j+1)*f.natDegree := by nlinarith [Nat.mul_le_mul_left (j+1) hn]
    omega


/-- At the first nonzero moment r, the leading term in the translated power has degree
w·deg(f) − r. Composition drops the degree further if deg(f) is greater than one. -/
private theorem affine_of_small {U : Finset (ZMod p)} (hne : U.Nonempty) (hz : 0 ∉ U)
    (hcard : 2*U.card ≤ p-1) (π : Equiv.Perm (ZMod p))
    (hinv : ∀ x y, x-y ∈ U ↔ π x - π y ∈ U) :
    ∃ a b : ZMod p, ∀ x, π x = a*x+b := by
  classical
  let f : (ZMod p)[X] := Lagrange.interpolate univ id π
  have he (x : ZMod p) : f.eval x = π x :=
    Lagrange.eval_interpolate_at_node _ Function.injective_id.injOn (mem_univ x)
  have hf : f ≠ 0 := by
    intro h
    have e : π 0 = π 1 := by rw [← he, ← he, h]; simp
    exact zero_ne_one (π.injective e)
  have hfp : f.natDegree < p := by
    apply (natDegree_lt_iff_degree_lt hf).mpr
    have H := Lagrange.degree_interpolate_lt (s := (univ : Finset (ZMod p))) π
      Function.injective_id.injOn
    simpa [f] using H
  have low : f.natDegree ≤ 1 := by
    by_contra! hn
    obtain ⟨k, hk, hku, hkm⟩ := exists_moment hne hz
    let hex : ∃ i, 0 < i ∧ moment U i ≠ 0 := ⟨k,hk,hkm⟩
    let r := Nat.find hex
    have hr : 0 < r ∧ moment U r ≠ 0 := Nat.find_spec hex
    have hrk : r ≤ k := Nat.find_min' hex ⟨hk,hkm⟩
    have lower (i : ℕ) (hi : 0 < i) (hir : i < r) : moment U i = 0 := by
      by_contra hm
      exact Nat.find_min hex hir ⟨hi,hm⟩
    let n := f.natDegree
    let w := (p-1)/n
    have hn' : 1 < n := hn
    have hnp : n < p := hfp
    have hw : 0 < w := Nat.div_pos (by omega) (by omega)
    have split : (p-1)%n + n*w = p-1 := Nat.mod_add_div (p-1) n
    have small := Nat.mod_lt (p-1) (by omega : 0 < n)
    have hwle : n ≤ n*w := by simpa using Nat.mul_le_mul_left n hw
    have rle : r ≤ w*n := by rw [Nat.mul_comm]; omega
    have deg : (f^w).natDegree = w*n := natDegree_pow f w
    have dlt : n*w < p := by omega
    have iden := commute π he hinv (w := w) dlt
    have L := diff_first_coeff hr.1 lower (f^w) (deg ▸ rle)
    have R := high_composed_coeff hr.1 lower f hn w rle
    rw [iden, deg, R] at L
    have nz : ((w*n).choose r : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp
        ((Fact.out : p.Prime).coprime_choose_of_lt (by simpa [Nat.mul_comm] using dlt) rle)
    exact (mul_ne_zero (mul_ne_zero hr.2 nz) (leadingCoeff_ne_zero.mpr (pow_ne_zero _ hf))) L.symm
  obtain ⟨a,b,hf⟩ := exists_eq_X_add_C_of_natDegree_le_one low
  exact ⟨a,b,fun x => by rw [← he, hf]; simp⟩


private theorem affine_of_color {U : Finset (ZMod p)} (hne : U.Nonempty) (hz : 0 ∉ U)
    (hmiss : ∃ x : ZMod p, x ≠ 0 ∧ x ∉ U) (π : Equiv.Perm (ZMod p))
    (hinv : ∀ x y, x-y ∈ U ↔ π x - π y ∈ U) :
    ∃ a b : ZMod p, ∀ x, π x = a*x+b := by
  classical
  by_cases small : 2*U.card ≤ p-1
  · exact affine_of_small hne hz small π hinv
  let V := (univ.erase (0 : ZMod p)) \ U
  have mem (x : ZMod p) : x ∈ V ↔ x ≠ 0 ∧ x ∉ U := by simp [V]
  have subset : U ⊆ univ.erase 0 := by
    intro x hx
    exact mem_erase.mpr ⟨fun h => hz (h ▸ hx), mem_univ x⟩
  have count : V.card = p-1-U.card := by
    simp [V, card_sdiff_of_subset subset, card_erase_of_mem]
  obtain ⟨t,ht⟩ := hmiss
  apply affine_of_small (U := V) ⟨t,(mem t).mpr ht⟩ (by simp [mem]) (by omega) π
  intro x y
  simpa only [mem, sub_ne_zero, ne_eq, π.injective.eq_iff] using
    and_congr (show (x ≠ y) ↔ (π x ≠ π y) by simp) (not_congr (hinv x y))

/-- A cycle of order p gives coordinates in which its powers act by every translation. -/
private theorem chart {G B : Type} [Group G] [Finite G] [Finite B]
    (ρ : G →* Equiv.Perm B) (hinj : Function.Injective ρ) (hp : (Nat.card B).Prime)
    (trans : ∀ b c : B, ∃ g : G, ρ g b = c) :
    ∃ e : ZMod (Nat.card B) ≃ B, ∀ t, ∃ g : G, ∀ x, ρ g (e x) = e (x+t) := by
  classical
  let p := Nat.card B
  have : Fact p.Prime := ⟨hp⟩
  let := Fintype.ofFinite B
  let : MulAction G B := MulAction.compHom B ρ
  have : MulAction.IsPretransitive G B := ⟨trans⟩
  obtain ⟨b⟩ : Nonempty B := Fintype.card_pos_iff.mp (by simpa only [← Nat.card_eq_fintype_card] using hp.pos)
  have dvd : p ∣ Nat.card G := by
    change Nat.card B ∣ Nat.card G
    rw [← MulAction.index_stabilizer_of_transitive G b]
    exact (MulAction.stabilizer G b).index_dvd_card
  obtain ⟨s, hs⟩ := exists_prime_orderOf_dvd_card' (G := G) p dvd
  let σ := ρ s
  have ord : orderOf σ = p := (orderOf_injective ρ hinj _).trans hs
  have cp : Fintype.card B = p := Nat.card_eq_fintype_card.symm
  have cyc := Equiv.Perm.isCycle_of_prime_order'' (σ := σ) (cp ▸ hp) (ord.trans cp.symm)
  have supp : σ.support = univ := σ.support.eq_univ_of_card (cyc.orderOf.symm.trans (ord.trans cp.symm))
  have moved (x : B) : σ x ≠ x := Equiv.Perm.mem_support.mp (supp ▸ mem_univ x)
  let f (x : ZMod p) : B := (σ^x.val) b
  have onto : Function.Surjective f := by
    intro y
    obtain ⟨i,hi,hy⟩ := (cyc.sameCycle (moved b) (moved y)).exists_pow_eq'
    exact ⟨(i : ZMod p), by simpa [f, ZMod.val_natCast_of_lt (ord ▸ hi)] using hy⟩
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨onto, by rw [ZMod.card,cp]⟩)
  refine ⟨e, fun t => ⟨s^t.val, ?_⟩⟩
  intro x
  change ρ (s^t.val) ((σ ^ x.val) b) = (σ ^ (x+t).val) b
  rw [map_pow]
  change ((σ ^ t.val * σ ^ x.val) : Equiv.Perm B) b = _
  rw [← pow_add, ZMod.val_add]
  change (σ ^ (t.val+x.val)) b = (σ ^ ((x.val+t.val)%p)) b
  rw [← ord, pow_mod_orderOf, Nat.add_comm]


private theorem affine_order {G : Type} [Group G] [Finite G]
    (A : G →* Equiv.Perm (ZMod p)) (inj : Function.Injective A)
    (aff : ∀ g, ∃ a b : ZMod p, ∀ x, A g x = a*x+b) :
    Nat.card G ≤ p*(p-1) := by
  classical
  choose a b rep using aff
  have nz (g : G) : a g ≠ 0 := by
    intro h
    exact zero_ne_one ((A g).injective (show A g 0 = A g 1 by simp [rep,h]))
  let enc (g : G) : ZMod p × (ZMod p)ˣ := (b g, Units.mk0 (a g) (nz g))
  have oneToOne : Function.Injective enc := by
    intro g h eq
    have heq : b g = b h := congrArg Prod.fst eq
    have aeq : a g = a h := congrArg (fun v : ZMod p × (ZMod p)ˣ => v.2.val) eq
    apply inj
    ext x
    simp only [rep, aeq, heq]
  simpa only [Nat.card_prod, Nat.card_eq_fintype_card (α := ZMod p),
    Nat.card_eq_fintype_card (α := (ZMod p)ˣ), Fintype.card_units, ZMod.card]
    using Nat.card_le_card_of_injective enc oneToOne

/-- An orbit of ordered pairs gives a proper nonempty set of differences when double
transitivity fails. Every element must then act by an affine permutation. -/
private theorem in_coordinates {G : Type} [Group G] [Finite G]
    (A : G →* Equiv.Perm (ZMod p)) (inj : Function.Injective A)
    (translation : ∀ t, ∃ g : G, ∀ x, A g x = x+t) :
    Nat.card G ≤ p*(p-1) ∨
      ∀ a b c d : ZMod p, a ≠ b → c ≠ d → ∃ g : G, A g a = c ∧ A g b = d := by
  classical
  by_cases dbl : ∀ a b c d : ZMod p, a ≠ b → c ≠ d → ∃ g : G, A g a = c ∧ A g b = d
  · exact Or.inr dbl
  left
  push Not at dbl
  obtain ⟨a,b,c,d,hab,hcd,bad⟩ := dbl
  let R (x y : ZMod p) : Prop := ∃ g : G, A g a = x ∧ A g b = y
  have forward (g : G) {x y} : R x y → R (A g x) (A g y) := by
    rintro ⟨h,rfl,rfl⟩
    exact ⟨g*h, by simp, by simp⟩
  have invariant (g : G) (x y) : R x y ↔ R (A g x) (A g y) :=
    ⟨forward g, fun h => by simpa using forward g⁻¹ h⟩
  let U := univ.filter fun u : ZMod p => R u 0
  have normalize (x y : ZMod p) : x-y ∈ U ↔ R x y := by
    obtain ⟨g,hg⟩ := translation (-y)
    simpa [U, hg, sub_eq_add_neg] using (invariant g x y).symm
  have hzero : 0 ∉ U := by
    intro h
    obtain ⟨g,l,r⟩ := (normalize 0 0).mp (by simpa using h)
    exact hab ((A g).injective (l.trans r.symm))
  have inU : a-b ∈ U := (normalize a b).mpr ⟨1,by simp,by simp⟩
  have outU : c-d ∉ U := by
    intro h
    obtain ⟨g,l,r⟩ := (normalize c d).mp h
    exact bad g l r
  apply affine_order A inj
  intro g
  apply affine_of_color ⟨_,inU⟩ hzero ⟨c-d,sub_ne_zero.mpr hcd,outU⟩ (A g)
  intro x y
  exact (normalize x y).trans ((invariant g x y).trans (normalize _ _).symm)

theorem prime_degree {G B : Type} [Group G] [Finite G] [Finite B]
    (ρ : G →* Equiv.Perm B) (hinj : Function.Injective ρ) (hp : (Nat.card B).Prime)
    (trans : ∀ b c : B, ∃ g : G, ρ g b = c) :
    Nat.card G ≤ Nat.card B * (Nat.card B - 1) ∨
      ∀ a b c d : B, a ≠ b → c ≠ d → ∃ g : G, ρ g a = c ∧ ρ g b = d := by
  classical
  have : Fact (Nat.card B).Prime := ⟨hp⟩
  obtain ⟨e, shift⟩ := chart ρ hinj hp trans
  let A := e.symm.permCongrHom.toMonoidHom.comp ρ
  have coord (g : G) (x : ZMod (Nat.card B)) : A g x = e.symm (ρ g (e x)) := rfl
  have translations (t) : ∃ g : G, ∀ x, A g x = x+t := by
    obtain ⟨g,h⟩ := shift t
    exact ⟨g, fun x => by simp [coord,h]⟩
  rcases in_coordinates A (e.symm.permCongrHom.injective.comp hinj) translations with size|dbl
  · exact Or.inl size
  · right
    intro a b c d hab hcd
    obtain ⟨g,h₁,h₂⟩ := dbl (e.symm a) (e.symm b) (e.symm c) (e.symm d)
      (e.symm.injective.ne hab) (e.symm.injective.ne hcd)
    exact ⟨g, e.symm.injective (by simpa only [coord,e.apply_symm_apply] using h₁),
      e.symm.injective (by simpa only [coord,e.apply_symm_apply] using h₂)⟩

end KantorPrimeDegree

theorem OMA.solution : OMA.R_arxiv_2610_38819_R1.H1 := by
  intro G B _ _ _ ρ faithful prime transitive
  exact KantorPrimeDegree.prime_degree ρ faithful prime transitive
