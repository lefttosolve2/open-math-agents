import OMAStatements.S_arxiv_2405_11725

namespace OMA.X_arxiv_2405_11725

open DihedralGroup OMA.S_arxiv_2405_11725

abbrev D (n : ℕ) := DihedralGroup n

abbrev F := FreeGroup (Fin 2)

abbrev Signs := Multiplicative (ZMod 2)

def reduceD {m n : ℕ} (h : m ∣ n) : D n →* D m where
  toFun
    | r i => r (ZMod.castHom h (ZMod m) i)
    | sr i => sr (ZMod.castHom h (ZMod m) i)
  map_one' := by change r (ZMod.castHom h (ZMod m) 0) = r 0; rw [map_zero]
  map_mul' x y := by cases x <;> cases y <;> simp [-ZMod.castHom_apply]

@[simp] lemma reduce_r {m n : ℕ} (h : m ∣ n) (i : ZMod n) :
    reduceD h (r i) = r (ZMod.castHom h (ZMod m) i) := rfl

@[simp] lemma reduce_sr {m n : ℕ} (h : m ∣ n) (i : ZMod n) :
    reduceD h (sr i) = sr (ZMod.castHom h (ZMod m) i) := rfl

def reduceTriple {m n : ℕ} (h : m ∣ n) :
    D n × D n × D n →* D m × D m × D m :=
  (reduceD h).prodMap ((reduceD h).prodMap (reduceD h))

lemma reduce_psi {m n : ℕ} (h : m ∣ n) :
    (reduceTriple h).comp (ψF n) = ψF m := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i <;> simp [ψF, reduceTriple, DihedralGroup.r_mul_sr, -ZMod.castHom_apply]

def signMap (n : ℕ) : D n →* Signs where
  toFun
    | r _ => 1
    | sr _ => Multiplicative.ofAdd 1
  map_one' := rfl
  map_mul' x y := by
    cases x <;> cases y
    · rfl
    · exact (one_mul _).symm
    · exact (mul_one _).symm
    · change (0 : ZMod 2) = 1 + 1
      decide

def rotMap : D 2 →* Signs where
  toFun
    | r i => Multiplicative.ofAdd i
    | sr i => Multiplicative.ofAdd i
  map_one' := rfl
  map_mul' x y := by
    cases x with
    | r i =>
      cases y with
      | r j => rfl
      | sr j =>
        change Multiplicative.ofAdd (j - i) = Multiplicative.ofAdd (i + j)
        simp [sub_eq_add_neg, ZMod.neg_eq_self_mod_two, add_comm]
    | sr i =>
      cases y with
      | r j => rfl
      | sr j =>
        change Multiplicative.ofAdd (j - i) = Multiplicative.ofAdd (i + j)
        simp [sub_eq_add_neg, ZMod.neg_eq_self_mod_two, add_comm]

@[simp] lemma sign_r (n : ℕ) (i : ZMod n) : signMap n (r i) = 1 := rfl
@[simp] lemma sign_sr (n : ℕ) (i : ZMod n) :
    signMap n (sr i) = Multiplicative.ofAdd 1 := rfl
@[simp] lemma rot_r (i : ZMod 2) : rotMap (r i) = Multiplicative.ofAdd i := rfl
@[simp] lemma rot_sr (i : ZMod 2) : rotMap (sr i) = Multiplicative.ofAdd i := rfl

def rep₁ (n : ℕ) : F →* D n := (MonoidHom.fst _ _).comp (ψF n)

def rep₂ (n : ℕ) : F →* D n :=
  (MonoidHom.fst _ _).comp ((MonoidHom.snd _ _).comp (ψF n))

def rep₃ (n : ℕ) : F →* D n :=
  (MonoidHom.snd _ _).comp ((MonoidHom.snd _ _).comp (ψF n))

lemma sign_rep₁ (n : ℕ) : (signMap 2).comp (rep₁ 2) = (signMap n).comp (rep₁ n) := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i <;> simp [rep₁, ψF, DihedralGroup.r_mul_sr]

lemma sign_rep₂ (n : ℕ) : (signMap 2).comp (rep₂ 2) = (signMap n).comp (rep₂ n) := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i <;> simp [rep₂, ψF, DihedralGroup.r_mul_sr]

lemma sign_rep₃ (n : ℕ) : (signMap 2).comp (rep₃ 2) = (signMap n).comp (rep₃ n) := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i <;> simp [rep₃, ψF, DihedralGroup.r_mul_sr]

lemma rot_rep₁ (n : ℕ) : rotMap.comp (rep₁ 2) =
    (signMap n).comp (rep₁ n) * (signMap n).comp (rep₂ n) := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i <;> simp [rep₁, rep₂, ψF, DihedralGroup.r_mul_sr, ZMod.neg_eq_self_mod_two]

lemma rot_rep₂ (n : ℕ) : rotMap.comp (rep₂ 2) = (signMap n).comp (rep₁ n) := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i <;> simp [rep₁, rep₂, ψF, DihedralGroup.r_mul_sr]

lemma rot_rep₃ (n : ℕ) : rotMap.comp (rep₃ 2) = (signMap n).comp (rep₁ n) := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i <;> simp [rep₁, rep₃, ψF, DihedralGroup.r_mul_sr, ZMod.neg_eq_self_mod_two]

lemma sign_rot_eq_one (x : D 2) (hs : signMap 2 x = 1) (hr : rotMap x = 1) : x = 1 := by
  cases x with
  | r i =>
    change Multiplicative.ofAdd i = Multiplicative.ofAdd 0 at hr
    rw [show i = 0 from congrArg Multiplicative.toAdd hr, DihedralGroup.r_zero]
  | sr i =>
    change Multiplicative.ofAdd (1 : ZMod 2) = Multiplicative.ofAdd 0 at hs
    exact (one_ne_zero (congrArg Multiplicative.toAdd hs)).elim

lemma eval_reduce_two {n : ℕ} (w : F) (hw : ψF n w = 1) : ψF 2 w = 1 := by
  have hn₁ : rep₁ n w = 1 := congrArg Prod.fst hw
  have hn₂ : rep₂ n w = 1 := congrArg (fun x ↦ x.2.1) hw
  have hn₃ : rep₃ n w = 1 := congrArg (fun x ↦ x.2.2) hw
  have hs₁ := DFunLike.congr_fun (sign_rep₁ n) w
  have hs₂ := DFunLike.congr_fun (sign_rep₂ n) w
  have hs₃ := DFunLike.congr_fun (sign_rep₃ n) w
  have hr₁ := DFunLike.congr_fun (rot_rep₁ n) w
  have hr₂ := DFunLike.congr_fun (rot_rep₂ n) w
  have hr₃ := DFunLike.congr_fun (rot_rep₃ n) w
  simp only [MonoidHom.comp_apply, MonoidHom.mul_apply, hn₁, hn₂, hn₃, map_one, one_mul]
    at hs₁ hs₂ hs₃ hr₁ hr₂ hr₃
  exact Prod.ext (sign_rot_eq_one _ hs₁ hr₁)
    (Prod.ext (sign_rot_eq_one _ hs₂ hr₂) (sign_rot_eq_one _ hs₃ hr₃))

lemma crt_dihedral {n : ℕ} (hn : Odd n) (x : D (2 * n))
    (h₁ : reduceD (dvd_mul_left n 2) x = 1)
    (h₂ : reduceD (dvd_mul_right 2 n) x = 1) : x = 1 := by
  have : NeZero (2 * n) := ⟨by have := hn.pos; omega⟩
  cases x with
  | r i =>
    have hd₁ : n ∣ i.val := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [← map_natCast (ZMod.castHom (dvd_mul_left n 2) (ZMod n)), ZMod.natCast_zmod_val]
      exact DihedralGroup.r.inj (h₁.trans DihedralGroup.one_def)
    have hd₂ : 2 ∣ i.val := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [← map_natCast (ZMod.castHom (dvd_mul_right 2 n) (ZMod 2)), ZMod.natCast_zmod_val]
      exact DihedralGroup.r.inj (h₂.trans DihedralGroup.one_def)
    have hzero : i = 0 := by
      rw [← ZMod.natCast_zmod_val i, ZMod.natCast_eq_zero_iff]
      exact hn.coprime_two_left.mul_dvd_of_dvd_of_dvd hd₂ hd₁
    simp [hzero]
  | sr i =>
    change sr _ = r 0 at h₁
    cases h₁

theorem equal_kernels (n : ℕ) (_hn : 3 ≤ n) (hodd : Odd n) :
    (ψ n).ker = (ψ (2 * n)).ker := by
  ext w
  change ψF n w.1 = 1 ↔ ψF (2 * n) w.1 = 1
  have hN := DFunLike.congr_fun (reduce_psi (dvd_mul_left n 2)) w.1
  have h2 := DFunLike.congr_fun (reduce_psi (dvd_mul_right 2 n)) w.1
  simp only [MonoidHom.comp_apply] at hN h2
  constructor
  · intro hw
    have hw₂ := eval_reduce_two w.1 hw
    rw [hw] at hN
    rw [hw₂] at h2
    have H₁ := crt_dihedral hodd (ψF (2 * n) w.1).1 (congrArg Prod.fst hN) (congrArg Prod.fst h2)
    have H₂ := crt_dihedral hodd (ψF (2 * n) w.1).2.1
      (congrArg (fun p ↦ p.2.1) hN) (congrArg (fun p ↦ p.2.1) h2)
    have H₃ := crt_dihedral hodd (ψF (2 * n) w.1).2.2
      (congrArg (fun p ↦ p.2.2) hN) (congrArg (fun p ↦ p.2.2) h2)
    exact Prod.ext H₁ (Prod.ext H₂ H₃)
  · intro hw
    rw [hw, map_one] at hN
    exact hN.symm

end OMA.X_arxiv_2405_11725

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_11725.main := by
  exact OMA.X_arxiv_2405_11725.equal_kernels
