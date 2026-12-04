import OMAStatements.S_arxiv_1810_02015
import Mathlib
open OMA.S_arxiv_1810_02015
noncomputable section
private abbrev Z := Fin 0 → ℤ
private def rp : RootPairing (Fin 0) ℤ Z Z where
  toLinearMap := 0
  isPerfPair_toLinearMap := by constructor <;> exact ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0, Subsingleton.elim ..⟩⟩
  root := ⟨0, fun i => nomatch i⟩
  coroot := ⟨0, fun i => nomatch i⟩
  root_coroot_two i := nomatch i
  reflectionPerm i := nomatch i
  reflectionPerm_root i := nomatch i
  reflectionPerm_coroot i := nomatch i
private instance : rp.IsReduced := ⟨fun i => nomatch i⟩
private def base : rp.Base := ⟨∅, by simp, by simp, (fun i => nomatch i), (fun i => nomatch i)⟩
private instance : Subsingleton rp.weylGroup := by
  constructor
  intro a b
  have ha := a.property
  have hb := b.property
  simp [RootPairing.weylGroup] at ha hb
  exact ha.trans hb.symm
private instance : Unique (ExtendedWeyl rp) := ⟨⟨WeylOne rp⟩, fun _ => Subsingleton.elim ..⟩
private abbrev W := ExtendedWeyl rp
private def bas : Module.Basis W Coeff Coeff := Module.Basis.singleton W Coeff
@[simp] private lemma bas_val (x : W) : bas x = 1 := by simp [bas]
@[simp] private lemma bas_rep (x : W) : bas.repr 1 x = 1 := by rw [← bas_val x, Module.Basis.repr_self]; simp
@[simp] private lemma len (x : W) : Length rp base x = 0 := by simp [Length]
private lemma coeff1 (n : ℤ) : (1 : Coeff).coeff n = if 0 = n then 1 else 0 := by
  change (Finsupp.single (0 : ℤ) (1 : ℤ)) n = _
  rw [Finsupp.single_apply]
private def dat : HeckeDatum rp base Coeff where
  T := bas
  Tunit := fun _ => 1
  Tunit_eq := by simp
  T_identity := by simp
  T_mul := by simp
  T_quadratic := by simp [Simple]
  kl := fun x => Finsupp.single x 1
  kl_diagonal := by simp
  kl_lower := by intro x y h; exact (h (Subsingleton.elim ..)).elim
  kl_bar := by simp [Finsupp.sum_single_index]
  C := bas
  C_eq := by simp [Finsupp.sum_single_index, signed, sign]
  a := fun _ => 0
  a_def := by intro z; refine ⟨?_, fun _ _ => Nat.zero_le _⟩; intro x y n hn; simp_all [coeff1, ne_of_gt (show 0 > n by simpa using hn)]
private lemma phi (x z : W) : phiCoordinate dat x z = 1 := by
  classical
  simp [phiCoordinate, Distinguished, dat, finsum_unique, Subsingleton.elim (WeylOne rp) default, coeff1]
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1810_02015.main) := by
  classical
  intro h
  letI : Fintype rp.weylGroup := Fintype.ofSubsingleton 1
  obtain ⟨c,t,_,hc,_,hn,_⟩ := h rp base dat inferInstance default
  have eq := hc default 0
  have nonpos := (hn default).2 0
  have ho : toSeries 1 = 1 := by ext n; simp [toSeries, coeff1, HahnSeries.coeff_one, eq_comm]
  simp [phi, ho, finsum_unique] at eq
  omega
