import OMAStatements.S_mo_294278

namespace FundamentalF4

abbrev Quad (R : Type) := R × R × R × R

def dot {R : Type} [Semiring R] (x y : Quad R) : R :=
  x.1 * y.1 + x.2.1 * y.2.1 + x.2.2.1 * y.2.2.1 + x.2.2.2 * y.2.2.2

-- Twice the usual coordinates of the roots, with the four simple roots first.
def table : Array (Quad ℤ) := #[
  (0, 2, -2, 0), (0, 0, 2, -2), (0, 0, 0, 2), (1, -1, -1, -1),
  (-2, -2, 0, 0), (-2, 0, -2, 0), (-2, 0, 0, -2), (-2, 0, 0, 0),
  (-2, 0, 0, 2), (-2, 0, 2, 0), (-2, 2, 0, 0), (-1, -1, -1, -1),
  (-1, -1, -1, 1), (-1, -1, 1, -1), (-1, -1, 1, 1), (-1, 1, -1, -1),
  (-1, 1, -1, 1), (-1, 1, 1, -1), (-1, 1, 1, 1), (0, -2, -2, 0),
  (0, -2, 0, -2), (0, -2, 0, 0), (0, -2, 0, 2), (0, -2, 2, 0),
  (0, 0, -2, -2), (0, 0, -2, 0), (0, 0, -2, 2), (0, 0, 0, -2),
  (0, 0, 2, 0), (0, 0, 2, 2), (0, 2, 0, -2), (0, 2, 0, 0),
  (0, 2, 0, 2), (0, 2, 2, 0), (1, -1, -1, 1), (1, -1, 1, -1),
  (1, -1, 1, 1), (1, 1, -1, -1), (1, 1, -1, 1), (1, 1, 1, -1),
  (1, 1, 1, 1), (2, -2, 0, 0), (2, 0, -2, 0), (2, 0, 0, -2),
  (2, 0, 0, 0), (2, 0, 0, 2), (2, 0, 2, 0), (2, 2, 0, 0)
]

def r (i : Fin 48) : Quad ℤ := table[i.val]'(by exact i.isLt)

-- Coroots are scaled so that the pairing is one quarter of the dot product.
def c (i : Fin 48) : Quad ℤ :=
  if dot (r i) (r i) = 4 then (2 : ℤ) • r i else r i

def pairZ (i j : Fin 48) : ℤ := dot (r i) (c j) / 4

def index (x : Quad ℤ) : List (Quad ℤ) → ℕ
  | [] => 0
  | y :: ys => if x = y then 0 else index x ys + 1

def reflect (i j : Fin 48) : Fin 48 :=
  Fin.ofNat 48 (index (r j - pairZ j i • r i) table.toList)

theorem diagonal (i : Fin 48) : dot (r i) (c i) = 8 := by
  fin_cases i <;> decide

theorem pair_cert (i j : Fin 48) : 4 * pairZ i j = dot (r i) (c j) := by
  fin_cases i <;> revert j <;> decide

def Reflects (i j : Fin 48) : Prop :=
  r j - pairZ j i • r i = r (reflect i j) ∧
  c j - pairZ i j • c i = c (reflect i j)

-- Check reflections in batches to keep each finite calculation small.
def rowIndex (block : Fin 6) (i : Fin 8) : Fin 48 :=
  ⟨block.val * 8 + i.val, by omega⟩

theorem reflect_block_0 (i : Fin 8) (j : Fin 48) : Reflects (rowIndex 0 i) j := by
  fin_cases i <;> unfold Reflects <;> revert j <;> decide

theorem reflect_block_1 (i : Fin 8) (j : Fin 48) : Reflects (rowIndex 1 i) j := by
  fin_cases i <;> unfold Reflects <;> revert j <;> decide

theorem reflect_block_2 (i : Fin 8) (j : Fin 48) : Reflects (rowIndex 2 i) j := by
  fin_cases i <;> unfold Reflects <;> revert j <;> decide

theorem reflect_block_3 (i : Fin 8) (j : Fin 48) : Reflects (rowIndex 3 i) j := by
  fin_cases i <;> unfold Reflects <;> revert j <;> decide

theorem reflect_block_4 (i : Fin 8) (j : Fin 48) : Reflects (rowIndex 4 i) j := by
  fin_cases i <;> unfold Reflects <;> revert j <;> decide

theorem reflect_block_5 (i : Fin 8) (j : Fin 48) : Reflects (rowIndex 5 i) j := by
  fin_cases i <;> unfold Reflects <;> revert j <;> decide

theorem reflect_blocks (block : Fin 6) (i : Fin 8) (j : Fin 48) :
    Reflects (rowIndex block i) j := by
  fin_cases block
  · exact reflect_block_0 i j
  · exact reflect_block_1 i j
  · exact reflect_block_2 i j
  · exact reflect_block_3 i j
  · exact reflect_block_4 i j
  · exact reflect_block_5 i j

theorem reflect_cert (i j : Fin 48) :
    r j - pairZ j i • r i = r (reflect i j) ∧
    c j - pairZ i j • c i = c (reflect i j) := by
  let block : Fin 6 := ⟨i.val / 8, by omega⟩
  let offset : Fin 8 := ⟨i.val % 8, by omega⟩
  have hi : rowIndex block offset = i := by
    apply Fin.ext
    change i.val / 8 * 8 + i.val % 8 = i.val
    omega
  change Reflects i j
  simpa only [hi] using reflect_blocks block offset j

-- Distinct, nonopposite roots have pairing product different from four.
theorem pair_tests (i j : Fin 48) :
    (r i = r j → i = j) ∧ (c i = c j → i = j) ∧
    (i = j ∨ r i = -r j ∨ pairZ i j * pairZ j i ≠ 4) := by
  fin_cases i <;> revert j <;> decide

abbrev V := Fin 4 → ℝ

def realVec (x : Quad ℤ) : V :=
  ![(x.1 : ℝ), (x.2.1 : ℝ), (x.2.2.1 : ℝ), (x.2.2.2 : ℝ)]

theorem realVec_injective : Function.Injective realVec := by
  rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ heq
  have h0 := congrFun heq 0
  have h1 := congrFun heq 1
  have h2 := congrFun heq 2
  have h3 := congrFun heq 3
  simp [realVec] at h0 h1 h2 h3
  simp [h0, h1, h2, h3]

theorem realVec_add (x y : Quad ℤ) : realVec (x + y) = realVec x + realVec y := by
  funext k
  fin_cases k <;> simp [realVec]

theorem realVec_sub (x y : Quad ℤ) : realVec (x - y) = realVec x - realVec y := by
  funext k
  fin_cases k <;> simp [realVec]

theorem realVec_neg (x : Quad ℤ) : realVec (-x) = -realVec x := by
  funext k
  fin_cases k <;> simp [realVec]

theorem realVec_smul (n : ℤ) (x : Quad ℤ) :
    realVec (n • x) = (n : ℝ) • realVec x := by
  funext k
  fin_cases k <;> simp [realVec, zsmul_eq_mul]

noncomputable def p : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  (1 / 4 : ℝ) • ∑ k : Fin 4,
    (LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.proj k) (LinearMap.proj k)

theorem p_apply (x y : V) : p x y = (1 / 4 : ℝ) * ∑ k, x k * y k := by
  simp [p, LinearMap.compl₁₂_apply, Finset.sum_apply]

theorem p_comm (x y : V) : p x y = p y x := by
  simp only [p_apply, mul_comm (x _) (y _)]

theorem p_single (x : V) (k : Fin 4) : p x (Pi.single k 1) = (1 / 4 : ℝ) * x k := by
  rw [p_apply]
  change (1 / 4 : ℝ) * (x ⬝ᵥ Pi.single k 1) = _
  simp

instance : p.IsPerfPair := by
  have hp : Function.Injective p := by
    intro x y h
    funext i
    have h' := DFunLike.congr_fun h (Pi.single i 1)
    rw [p_single, p_single] at h'
    linarith
  apply LinearMap.IsPerfPair.of_injective (p := p) hp
  intro x y h
  apply hp
  apply LinearMap.ext
  intro z
  simpa only [LinearMap.flip_apply, p_comm _ z] using DFunLike.congr_fun h z

theorem p_cast (x y : Quad ℤ) :
    p (realVec x) (realVec y) = (1 / 4 : ℝ) * (dot x y : ℤ) := by
  simp [p_apply, Fin.sum_univ_four, realVec, dot]

def rootEmb : Fin 48 ↪ V where
  toFun i := realVec (r i)
  inj' _ _ h := (pair_tests _ _).1 (realVec_injective h)

def corootEmb : Fin 48 ↪ V where
  toFun i := realVec (c i)
  inj' _ _ h := (pair_tests _ _).2.1 (realVec_injective h)

theorem p_diag (i : Fin 48) : p (rootEmb i) (corootEmb i) = 2 := by
  change p (realVec (r i)) (realVec (c i)) = 2
  rw [p_cast, diagonal]
  norm_num

theorem p_pair (i j : Fin 48) : p (rootEmb i) (corootEmb j) = (pairZ i j : ℝ) := by
  change p (realVec (r i)) (realVec (c j)) = _
  rw [p_cast, ← pair_cert i j]
  push_cast
  ring

noncomputable def pairing : RootPairing (Fin 48) ℝ V V :=
  RootPairing.mk' p rootEmb corootEmb p_diag
    (by
      rintro i _ ⟨j, rfl⟩
      refine ⟨reflect i j, ?_⟩
      change rootEmb (reflect i j) = rootEmb j - p (rootEmb j) (corootEmb i) • rootEmb i
      rw [p_pair]
      change realVec (r (reflect i j)) =
        realVec (r j) - (pairZ j i : ℝ) • realVec (r i)
      rw [← realVec_smul, ← realVec_sub, (reflect_cert i j).1])
    (by
      rintro i _ ⟨j, rfl⟩
      refine ⟨reflect i j, ?_⟩
      change corootEmb (reflect i j) = corootEmb j - p (rootEmb i) (corootEmb j) • corootEmb i
      rw [p_pair]
      change realVec (c (reflect i j)) =
        realVec (c j) - (pairZ i j : ℝ) • realVec (c i)
      rw [← realVec_smul, ← realVec_sub, (reflect_cert i j).2])

instance : pairing.IsCrystallographic where
  exists_value i j := ⟨pairZ i j, (p_pair i j).symm⟩

instance : pairing.IsReduced where
  eq_or_eq_neg i j h := by
    rcases (pair_tests i j).2.2 with hij | hij | hij
    · exact Or.inl (congrArg pairing.root hij)
    · right
      change realVec (r i) = -realVec (r j)
      rw [hij, realVec_neg]
    · exfalso
      apply hij
      rw [linearIndependent_fin2] at h
      have hj : rootEmb j ≠ 0 := by
        intro hj
        simpa [hj] using p_diag j
      have h' : ¬ ∀ a : ℝ, a • rootEmb j ≠ rootEmb i := by
        intro ha
        exact h ⟨hj, ha⟩
      push Not at h'
      obtain ⟨a, ha⟩ := h'
      have h₁ := congrArg (fun x => p x (corootEmb j)) ha
      have h₂ := congrArg (fun x => p x (corootEmb i)) ha
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, p_diag, p_pair] at h₁ h₂
      have hreal : (pairZ i j : ℝ) * (pairZ j i : ℝ) = 4 := by
        calc
          _ = (a * 2) * (pairZ j i : ℝ) := by rw [h₁]
          _ = 2 * (a * (pairZ j i : ℝ)) := by ring
          _ = 4 := by rw [h₂]; norm_num
      exact_mod_cast hreal

def simple : Fin 4 ↪ Fin 48 := Fin.castLEEmb (by decide)

def support : Finset (Fin 48) := Finset.univ.map simple

theorem support_range : (support : Set (Fin 48)) = Set.range simple := by
  simp [support]

def rows (dual : Bool) (i : Fin 48) : Quad ℤ := if dual then c i else r i

def coeff (dual : Bool) (x : Quad ℤ) : Fin 4 → ℤ :=
  ![(x.1 + x.2.1) / 2,
    (2 * x.1 + x.2.1 + x.2.2.1) / 2,
    (3 * x.1 + x.2.1 + x.2.2.1 + x.2.2.2) / (if dual then 4 else 2),
    x.1 / (if dual then 2 else 1)]

def combination (a : Fin 4 → ℤ) (v : Fin 4 → Quad ℤ) : Quad ℤ :=
  a 0 • v 0 + a 1 • v 1 + a 2 • v 2 + a 3 • v 3

theorem base_cert (dual : Bool) (i : Fin 48) :
    let v := rows dual
    let a := coeff dual (v i)
    v i = combination a (v ∘ simple) ∧
      ((∀ k, 0 ≤ a k) ∨ (∀ k, a k ≤ 0)) := by
  cases dual <;> fin_cases i <;> decide

def vectors (dual : Bool) (i : Fin 48) : V := realVec (rows dual i)

theorem simple_indep (dual : Bool) : LinearIndependent ℝ (vectors dual ∘ simple) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  have h2 := congrFun hg 2
  have h3 := congrFun hg 3
  cases dual <;>
    norm_num [Fin.sum_univ_four, vectors, rows, simple, realVec, r, c, table, dot,
      Fin.castLEEmb] at h0 h1 h2 h3
  all_goals
    first
    | change -(g 0 * 2) + g 1 * 2 + 0 + -g 3 = 0 at h2
      change 0 + -(g 1 * 2) + g 2 * 2 + -g 3 = 0 at h3
    | change -(g 0 * 2) + g 1 * 2 + 0 + -(g 3 * 2) = 0 at h2
      change 0 + -(g 1 * 2) + g 2 * 4 + -(g 3 * 2) = 0 at h3
    have hz0 : g 0 = 0 := by linarith only [h0, h1]
    have hz1 : g 1 = 0 := by linarith only [h0, hz0, h2]
    have hz2 : g 2 = 0 := by linarith only [h0, hz1, h3]
    fin_cases i
    · exact hz0
    · exact hz1
    · exact hz2
    · exact h0

theorem sum_in_closure (dual : Bool) (a : Fin 4 → ℤ) (ha : ∀ k, 0 ≤ a k) :
    (∑ k, (a k : ℝ) • vectors dual (simple k)) ∈
      AddSubmonoid.closure (vectors dual '' (support : Set (Fin 48))) := by
  apply AddSubmonoid.sum_mem
  intro k _
  have hk : simple k ∈ (support : Set (Fin 48)) := by
    rw [support_range]
    exact Set.mem_range_self k
  have hc := AddSubmonoid.subset_closure (Set.mem_image_of_mem (vectors dual) hk)
  have he : ((a k).toNat : ℝ) = (a k : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (ha k)
  rw [← he, Nat.cast_smul_eq_nsmul]
  exact AddSubmonoid.nsmul_mem _ hc _

theorem vectors_signed_mem (dual : Bool) (i : Fin 48) :
    vectors dual i ∈ AddSubmonoid.closure (vectors dual '' (support : Set (Fin 48))) ∨
    -vectors dual i ∈ AddSubmonoid.closure (vectors dual '' (support : Set (Fin 48))) := by
  let a := coeff dual (rows dual i)
  obtain ⟨he, hsign⟩ := base_cert dual i
  have hv : vectors dual i = ∑ k, (a k : ℝ) • vectors dual (simple k) := by
    have h := congrArg realVec he
    simpa only [vectors, a, combination, Function.comp_apply, realVec_add, realVec_smul,
      Fin.sum_univ_four] using h
  rcases hsign with hn | hn
  · left
    rw [hv]
    exact sum_in_closure dual a hn
  · right
    rw [hv, ← Finset.sum_neg_distrib]
    simpa only [Int.cast_neg, neg_smul] using
      sum_in_closure dual (fun k => -a k) (fun k => neg_nonneg.mpr (hn k))

noncomputable def base : pairing.Base where
  support := support
  linearIndepOn_root := by
    rw [support_range, linearIndepOn_range_iff simple.injective]
    exact simple_indep false
  linearIndepOn_coroot := by
    rw [support_range, linearIndepOn_range_iff simple.injective]
    exact simple_indep true
  root_mem_or_neg_mem := vectors_signed_mem false
  coroot_mem_or_neg_mem := vectors_signed_mem true

def parabolic : Finset (Fin 48) := {0, 1, 2}

def weight : V := realVec (0, 2, 2, 0)

theorem weight_span :
    weight ∈ Submodule.span ℝ ((fun i => pairing.root i) '' (parabolic : Set (Fin 48))) := by
  let S := Submodule.span ℝ ((fun i => pairing.root i) '' (parabolic : Set (Fin 48)))
  have hm (i : Fin 48) (hi : i ∈ parabolic) : pairing.root i ∈ S :=
    Submodule.subset_span (Set.mem_image_of_mem _ hi)
  have huZ : (0, 2, 2, 0) = r 0 + (2 : ℤ) • r 1 + (2 : ℤ) • r 2 := by decide
  have hu : weight = pairing.root 0 + (2 : ℝ) • pairing.root 1 + (2 : ℝ) • pairing.root 2 := by
    change realVec (0, 2, 2, 0) = realVec (r 0) + (2 : ℝ) • realVec (r 1) + (2 : ℝ) • realVec (r 2)
    simpa only [realVec_add, realVec_smul, Int.cast_ofNat] using congrArg realVec huZ
  rw [hu]
  exact S.add_mem (S.add_mem (hm 0 (by decide)) (S.smul_mem 2 (hm 1 (by decide))))
    (S.smul_mem 2 (hm 2 (by decide)))

theorem weight_pair (i : Fin 48) :
    pairing.coroot' i weight = (1 / 4 : ℝ) * (dot (0, 2, 2, 0) (c i) : ℤ) := by
  change p (realVec (0, 2, 2, 0)) (realVec (c i)) = _
  exact p_cast (0, 2, 2, 0) (c i)

theorem weight_fundamental :
    ∀ i ∈ parabolic, pairing.coroot' i weight = if i = 1 then (1 : ℝ) else 0 := by
  intro i hi
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by simpa [parabolic] using hi
  rcases hi' with rfl | rfl | rfl
  · rw [weight_pair, show dot (0, 2, 2, 0) (c 0) = 0 by decide]
    norm_num
  · rw [weight_pair, show dot (0, 2, 2, 0) (c 1) = 4 by decide]
    norm_num
  · rw [weight_pair, show dot (0, 2, 2, 0) (c 2) = 0 by decide, if_neg (by decide : (2 : Fin 48) ≠ 1)]
    norm_num

theorem weight_outside : pairing.coroot' 3 weight = -2 := by
  rw [weight_pair, show dot (0, 2, 2, 0) (c 3) = -8 by decide]
  norm_num

end FundamentalF4

open FundamentalF4

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_294278.main) := by
  intro h
  have hI : parabolic ⊆ base.support := by
    change parabolic ⊆ support
    decide
  have hb : (3 : Fin 48) ∈ base.support := by
    change (3 : Fin 48) ∈ support
    decide
  have hbad := @h (Fin 48) _ _ V V _ _ _ _ pairing _ _ base parabolic 1 weight
    hI (by decide) weight_span weight_fundamental 3 hb
  rw [weight_outside] at hbad
  exact (lt_irrefl _) hbad
