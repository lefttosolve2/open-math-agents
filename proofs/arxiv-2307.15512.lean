import OMAStatements.S_arxiv_2307_15512

namespace OMA.Hyper
open Finset

def sh {V : Type} (H : Set (Finset V)) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v => ∃ e ∈ H, u ∈ e ∧ v ∈ e

def mv {V : Type} (G : SimpleGraph V) (u v : V) : Prop := u = v ∨ G.Adj u v

def occ {V : Type} {m : ℕ} (cops : Fin m → V) (v : V) : Prop := v ∈ Set.range cops

def cap {V : Type} (G : SimpleGraph V) {m : ℕ} : ℕ → (Fin m → V) → V → Prop
  | 0, cops, robber => occ cops robber
  | rounds + 1, cops, robber =>
      occ cops robber ∨
        ∃ next : Fin m → V, (∀ i, mv G (cops i) (next i)) ∧
          (occ next robber ∨ ∀ v, mv G robber v → cap G rounds next v)

def win {V : Type} (G : SimpleGraph V) {m : ℕ} (c : Fin m → V) := ∀ r, ∃ s, cap G s c r

noncomputable def cn {V : Type} (G : SimpleGraph V) : ℕ := sInf {m | ∃ c : Fin m → V, win G c}

lemma some_win {V : Type} [Fintype V] (G : SimpleGraph V) : {m | ∃ c : Fin m → V, win G c}.Nonempty := by
  classical
  let e := (Fintype.equivFin V).symm
  exact ⟨_, e, fun r => ⟨0, ⟨e.symm r, e.apply_symm_apply r⟩⟩⟩

lemma congr_win {V : Type} (G : SimpleGraph V) (P : (m : ℕ) → ℕ → (Fin m → V) → V → Prop)
    (hP : ∀ m s c r, P m s c r = cap G s c r) :
    sInf {m | ∃ c : Fin m → V, ∀ r, ∃ s, P m s c r} = cn G := by
  simp only [cn, win, hP]

lemma sh_adj {V : Type} {H : Set (Finset V)} {x y : V} :
    (sh H).Adj x y ↔ x ≠ y ∧ ∃ e ∈ H, x ∈ e ∧ y ∈ e := by
  simp only [sh, SimpleGraph.fromRel_adj]
  aesop

lemma cap_more {V : Type} {G : SimpleGraph V} {m : ℕ} (s : ℕ) {c : Fin m → V} {r : V}
    (h : cap G s c r) : cap G (s+1) c r := by
  induction s generalizing c r with
  | zero => exact Or.inl h
  | succ s ih =>
    rcases h with h | ⟨d, hd, h | h⟩
    · exact Or.inl h
    · exact Or.inr ⟨d, hd, Or.inl h⟩
    · exact Or.inr ⟨d, hd, Or.inr (fun v hv => ih (h v hv))⟩

lemma cap_mono {V : Type} {G : SimpleGraph V} {m s t : ℕ} {c : Fin m → V} {r : V}
    (hst : s ≤ t) (h : cap G s c r) : cap G t c r := by
  induction hst with
  | refl => exact h
  | step _ ih => exact cap_more _ ih

lemma win_back {V : Type} [Fintype V] {G : SimpleGraph V} {m : ℕ} {c d : Fin m → V}
    (hm : ∀ i, mv G (c i) (d i)) (hw : win G d) : win G c := by
  classical
  choose T hT using hw
  intro r
  refine ⟨(∑ v, T v)+1, Or.inr ⟨d, hm, Or.inr ?_⟩⟩
  intro v _
  exact cap_mono (Finset.single_le_sum (fun j _ => Nat.zero_le (T j)) (Finset.mem_univ v)) (hT v)

lemma win_update {V : Type} [Fintype V] {G : SimpleGraph V} {m : ℕ}
    (c : Fin m → V) (i : Fin m) {u v : V} (w : G.Walk u v) :
    win G (Function.update c i v) → win G (Function.update c i u) := by
  induction w with
  | nil => exact id
  | @cons u v z hu w ih =>
    intro h
    apply win_back _ (ih h)
    intro j
    by_cases hji : j = i
    · subst j; exact Or.inr (by simpa using hu)
    · exact Or.inl (by simp [hji])

lemma win_any {V : Type} [Fintype V] {G : SimpleGraph V} (hc : G.Connected)
    {m : ℕ} (c d : Fin m → V) (hw : win G c) : win G d := by
  classical
  have hh (s : Finset (Fin m)) : win G (fun i => if i ∈ s then d i else c i) := by
    induction s using Finset.induction_on with
    | empty => simpa using hw
    | @insert i s hi ih =>
      obtain ⟨w⟩ := hc.preconnected (d i) (c i)
      let f := fun j => if j ∈ s then d j else c j
      have he : Function.update f i (c i) = f := by
        funext j
        by_cases hj : j = i <;> simp [hj, f, hi]
      have hd : Function.update f i (d i) = fun j => if j ∈ insert i s then d j else c j := by
        funext j
        by_cases hj : j = i <;> simp [hj, f]
      rw [← hd]
      apply win_update f i w
      rwa [he]
  simpa using hh univ

lemma iso_cap {V W : Type} {G : SimpleGraph V} {J : SimpleGraph W} (e : G ≃g J)
    {m : ℕ} (s : ℕ) (c : Fin m → V) (r : V) : cap J s (e ∘ c) (e r) ↔ cap G s c r := by
  have ho (d : Fin m → V) (x : V) : occ (e ∘ d) (e x) ↔ occ d x := by
    simp [occ, e.injective.eq_iff]
  have hm (x y : V) : mv J (e x) (e y) ↔ mv G x y := by
    simp [mv, e.injective.eq_iff, e.map_rel_iff]
  induction s generalizing c r with
  | zero => exact ho c r
  | succ s ih =>
    simp only [cap, ho]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨d, hd, hh⟩
      let d' := e.symm ∘ d
      have he : e ∘ d' = d := by funext i; simp [d']
      rw [← he] at hd hh
      refine ⟨d', fun i => (hm _ _).mp (hd i), ?_⟩
      rcases hh with h | h
      · exact Or.inl ((ho _ _).mp h)
      · exact Or.inr (fun v hv => (ih _ _).mp (h (e v) ((hm _ _).mpr hv)))
    · rintro ⟨d, hd, hh⟩
      refine ⟨e ∘ d, fun i => (hm _ _).mpr (hd i), ?_⟩
      rcases hh with h | h
      · exact Or.inl ((ho _ _).mpr h)
      · refine Or.inr ?_
        intro v
        obtain ⟨u,rfl⟩ := e.surjective v
        exact fun hv => (ih _ _).mpr (h u ((hm _ _).mp hv))

lemma iso_cn {V W : Type} {G : SimpleGraph V} {J : SimpleGraph W} (e : G ≃g J) : cn G = cn J := by
  unfold cn
  congr 1
  ext m
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨e ∘ c, ?_⟩
    intro r
    obtain ⟨u,rfl⟩ := e.surjective r
    obtain ⟨s,hs⟩ := hc u
    exact ⟨s,(iso_cap e s c u).mpr hs⟩
  · rintro ⟨c,hc⟩
    refine ⟨e.symm ∘ c, ?_⟩
    intro r
    obtain ⟨s,hs⟩ := hc (e r)
    refine ⟨s,(iso_cap e s _ r).mp ?_⟩
    have he : e ∘ (e.symm ∘ c) = c := by funext i; simp
    simpa only [he] using hs

def remap {V W : Type} (f : V ≃ W) (H : Set (Finset V)) : Set (Finset W) :=
  { e | ∃ u ∈ H, e = u.map f.toEmbedding }

def remap_iso {V W : Type} (f : V ≃ W) (H : Set (Finset V)) : sh H ≃g sh (remap f H) :=
  { toEquiv := f
    map_rel_iff' := by
      intro a b
      simp only [sh_adj, f.injective.ne_iff]
      apply and_congr_right
      intro _
      constructor
      · rintro ⟨e,⟨u,hu,rfl⟩,ha,hb⟩
        exact ⟨u,hu,by simpa using ha,by simpa using hb⟩
      · rintro ⟨u,hu,ha,hb⟩
        exact ⟨u.map f.toEmbedding,⟨u,hu,rfl⟩,by simpa using ha,by simpa using hb⟩ }

noncomputable def sel {X : Type} [Fintype X] (P : X → Prop) : Finset X :=
  @Finset.filter X P (Classical.decPred P) univ

@[simp] lemma mem_sel {X : Type} [Fintype X] {P : X → Prop} {x : X} : x ∈ sel P ↔ P x := by
  classical
  simp [sel]

lemma sel_sum_swap {I X : Type} [Fintype I] [Fintype X] (P : I → X → Prop) :
    (∑ x, (sel (fun i => P i x)).card) = ∑ i, (sel (P i)).card := by
  classical
  simp only [sel, Finset.card_filter]
  exact Finset.sum_comm

lemma sel_bi {I X : Type} [Fintype X] [DecidableEq X] (s : Finset I) (P : I → X → Prop) {d : ℕ}
    (h : ∀ i ∈ s, (sel (P i)).card ≤ d) :
    (s.biUnion (fun i => sel (P i))).card ≤ s.card*d := by
  refine card_biUnion_le.trans ?_
  simpa using (Finset.sum_le_sum h)

lemma two_sel {X : Type} [Fintype X] (P Q : X → Prop) (a b : ℕ)
    (hp : (sel P).card ≤ a) (hq : (sel Q).card ≤ b) : (sel fun x => P x ∨ Q x).card ≤ a+b := by
  classical
  have he : (sel fun x => P x ∨ Q x) = sel P ∪ sel Q := by ext x; simp
  rw [he]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add hp hq)

structure Arena (V A I B : Type) [Fintype I] where
  base : A → V
  nb : A → I → A
  allowed : V → V → Prop
  keep : V → A → Prop
  block : B → A → Prop
  shared : V → A → B → Prop
  hit : A → V → I → Prop
  risk : A → V → I → Prop
  extra : A → I → B
  step : ∀ r t, allowed (base r) (base (nb r t))
  guard : ∀ r c, keep c r → ¬ allowed c (base r)
  hit_count : ∀ r c, c ≠ base r → (sel (hit r c)).card ≤ 2
  one : ∀ r c, keep c r → ∀ a b, shared c r a → shared c r b → a = b
  share_next : ∀ r c t b, shared c (nb r t) b → risk r c t ∨ b = extra r t
  keep_next : ∀ r c d t, keep c r → allowed c d → ¬ hit r d t →
    (∀ b, shared c r b → ¬ block b (nb r t)) → keep d (nb r t)

namespace Arena
variable {V A I B : Type} [Fintype I] (a : Arena V A I B)

def good {m : ℕ} (R : ℕ) (c : Fin m → V) (r : A) :=
  (∀ i, a.keep (c i) r) ∧ ∃ S : Finset B, S.card ≤ R ∧ ∀ i b, a.shared (c i) r b → b ∈ S

lemma next [Fintype B] {m q R : ℕ} {c d : Fin m → V} {r : A}
    (hc : a.good R c r) (hd : ∀ i, a.allowed (c i) (d i))
    (hr : ∀ i, d i ≠ a.base r)
    (hB : ∀ r x, (sel (a.block x ∘ a.nb r)).card ≤ q)
    (hP : ∀ c', (sel (a.risk r c')).card ≤ q)
    (hR : q ≤ 4*R) (hRp : 0 < R)
    (hnum : 6*m+R*q < Fintype.card I) : ∃ t, a.good R d (a.nb r t) := by
  classical
  obtain ⟨hs, S, hS, hshared⟩ := hc
  let T := (univ : Finset (Fin m)).biUnion (fun i => sel (a.hit r (d i)))
  let U := S.biUnion (fun b => sel (a.block b ∘ a.nb r))
  let J := fun t => sel (fun i => a.risk r (d i) t)
  let W := sel fun t => R ≤ (J t).card
  have hT : T.card ≤ m*2 := by
    simpa [T] using sel_bi (univ : Finset (Fin m)) _ (fun i _ => a.hit_count r (d i) (hr i))
  have hU : U.card ≤ R*q := by
    apply (sel_bi S _ (fun b _ => hB r b)).trans
    exact Nat.mul_le_mul_right q hS
  have happ : (∑ t, (J t).card) ≤ m*q := by
    rw [sel_sum_swap (fun i => a.risk r (d i))]
    simpa using (Finset.sum_le_sum (fun (i : Fin m) (_ : i ∈ univ) => hP (d i)))
  have hW : W.card ≤ 4*m := by
    have hlt : W.card*R ≤ ∑ t ∈ W, (J t).card := by
      simpa using (Finset.sum_le_sum (s := W) (fun t ht => (mem_sel (P := fun t => R ≤ (J t).card)).mp ht))
    have hle := hlt.trans ((Finset.sum_le_sum_of_subset (Finset.subset_univ W)).trans happ)
    have hfin := hle.trans (Nat.mul_le_mul_left m hR)
    apply Nat.le_of_mul_le_mul_right (c := R) _ hRp
    simpa only [Nat.mul_left_comm, Nat.mul_assoc] using hfin
  have htot : ((T ∪ U) ∪ W).card < Fintype.card I := by
    have hh : ((T ∪ U) ∪ W).card ≤ (m*2+R*q)+4*m :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add hT hU)) hW)
    omega
  obtain ⟨t, ht⟩ : ∃ t, t ∉ (T ∪ U) ∪ W := by
    by_contra! h
    have he : (T ∪ U) ∪ W = univ := by
      ext t
      exact ⟨fun _ => mem_univ _, fun _ => h t⟩
    simp [he] at htot
  have hkeep (i : Fin m) : a.keep (d i) (a.nb r t) := by
    apply a.keep_next r (c i) (d i) t (hs i) (hd i)
    · intro hh
      apply ht
      exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨i, mem_univ _, mem_sel.mpr hh⟩))
    · intro b hb hnb
      apply ht
      exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨b, hshared i b hb, mem_sel.mpr hnb⟩))
  have hJ : (J t).card < R := by
    by_contra! hh
    exact ht (mem_union_right _ (mem_sel.mpr hh))
  let S' := insert (a.extra r t) ((J t).biUnion (fun i => sel (a.shared (d i) (a.nb r t))))
  have hsel (i : Fin m) : (sel (a.shared (d i) (a.nb r t))).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro b hb b' hb'
    exact a.one _ _ (hkeep i) _ _ (mem_sel.mp hb) (mem_sel.mp hb')
  refine ⟨t, hkeep, S', ?_, ?_⟩
  · have he := (card_insert_le (a.extra r t) _).trans (Nat.add_le_add_right (sel_bi (J t) _ (fun i _ => hsel i)) 1)
    change S'.card ≤ R
    simp only [Nat.mul_one] at he
    exact he.trans (by omega)
  · intro i b hb
    rcases a.share_next r (d i) t b hb with hi | he
    · exact mem_insert_of_mem (mem_biUnion.mpr ⟨i, mem_sel.mpr hi, mem_sel.mpr hb⟩)
    · rw [he]; exact mem_insert_self _ _

lemma no_cap [Fintype B] {G : SimpleGraph V} (hG : a.allowed = mv G) {m q R : ℕ}
    (hB : ∀ r x, (sel (a.block x ∘ a.nb r)).card ≤ q)
    (hP : ∀ r c', (sel (a.risk r c')).card ≤ q)
    (hR : q ≤ 4*R) (hRp : 0 < R) (hnum : 6*m+R*q < Fintype.card I)
    (s : ℕ) (c : Fin m → V) (r : A) (hc : a.good R c r) : ¬ cap G s c (a.base r) := by
  have guard {d : Fin m → V} {x : A} (hg : a.good R d x) (i : Fin m) : ¬ mv G (d i) (a.base x) := by
    rw [← hG]
    exact a.guard _ _ (hg.1 i)
  induction s generalizing c r with
  | zero =>
    rintro ⟨i,hi⟩
    exact guard hc i (Or.inl hi)
  | succ s ih =>
    rintro (⟨i,hi⟩ | ⟨d,hd,hh⟩)
    · exact guard hc i (Or.inl hi)
    have hn (i : Fin m) : d i ≠ a.base r := fun hi => guard hc i (hi ▸ hd i)
    rcases hh with ⟨i,hi⟩ | hh
    · exact hn i hi
    obtain ⟨t,ht⟩ := a.next hc (by rwa [hG]) hn hB (hP r) hR hRp hnum
    apply ih d (a.nb r t) ht
    apply hh
    rw [← hG]
    exact a.step r t

end Arena

structure Projection (F K : Type) [Field F] [Field K] [Algebra F K] where
  π : K →ₗ[F] F
  z : K
  pz : π z = 1
  ker : ∀ {x}, π x = 0 → ∃ t, algebraMap F K t = x

abbrev Point (K : Type) := Bool × K × K
abbrev Color (F : Type) := (Bool → F) × F
abbrev Vert (F K : Type) (L : ℕ) := Point K ⊕ (Color F × Fin L)

def inc {K : Type} [Field K] (r s : Point K) : Prop := r.1 ≠ s.1 ∧ r.2.2 + s.2.2 = r.2.1 * s.2.1

lemma inc_symm {K : Type} [Field K] {r s : Point K} (h : inc r s) : inc s r :=
  ⟨h.1.symm, by simpa only [add_comm, mul_comm] using h.2⟩

def nb {K : Type} [Field K] (r : Point K) (t : K) : Point K := (!r.1, t, r.2.1*t-r.2.2)

lemma inc_nb {K : Type} [Field K] (r : Point K) (t : K) : inc r (nb r t) := by
  rcases r with ⟨i, x, y⟩
  cases i <;> simp [inc, nb]

lemma nb_side {K : Type} [Field K] (r : Point K) (t : K) : r.1 ≠ (nb r t).1 := (inc_nb r t).1

def align {K : Type} (r s : Point K) : Prop := r.1 = s.1 ∧ r.2.1 = s.2.1

lemma bip_same {i j : Bool} (h : i ≠ !j) : i = j := by cases i <;> cases j <;> simp_all

lemma catch_one {K : Type} [Field K] {r a : Point K} (hne : a ≠ r) {t u : K}
    (ht : a = nb r t ∨ inc a (nb r t)) (hu : a = nb r u ∨ inc a (nb r u)) : t = u := by
  rcases ht with ht | ht <;> rcases hu with hu | hu
  · exact congrArg (fun x : Point K => x.2.1) (ht.symm.trans hu)
  · have h := congrArg (fun x : Point K => x.1) ht
    exact False.elim (hu.1 h)
  · have h := congrArg (fun x : Point K => x.1) hu
    exact False.elim (ht.1 h)
  have hside := bip_same ht.1
  have ha := ht.2
  have hb := hu.2
  change a.2.2 + (r.2.1*t-r.2.2) = a.2.1*t at ha
  change a.2.2 + (r.2.1*u-r.2.2) = a.2.1*u at hb
  by_contra htu
  have hc : (a.2.1-r.2.1)*(t-u) = 0 := by linear_combination hb-ha
  have hx := sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right (sub_ne_zero.mpr htu))
  rw [hx] at ha
  have hy : a.2.2 = r.2.2 := by linear_combination ha
  exact hne (Prod.ext hside (Prod.ext hx hy))

namespace Projection
variable {F K : Type} [Field F] [Field K] [Algebra F K] (d : Projection F K)

noncomputable def lift (t : F) : K := algebraMap F K t * d.z

@[simp] lemma pi_lift (t : F) : d.π (d.lift t) = t := by
  rw [lift, ← Algebra.smul_def, map_smul, d.pz, smul_eq_mul, mul_one]

lemma ker_prod {x y : K} (hx : d.π x = 0) (hy : d.π y = 0) : d.π (x*y) = 0 := by
  obtain ⟨s, rfl⟩ := d.ker hx
  rw [← Algebra.smul_def, map_smul, hy, smul_zero]

lemma mul_eq_zero_of_ker {x y : K} (hx : d.π x = 0) (hn : x ≠ 0)
    (hm : d.π (x*y) = 0) : d.π y = 0 := by
  obtain ⟨t, rfl⟩ := d.ker hx
  rw [← Algebra.smul_def, map_smul, smul_eq_mul] at hm
  exact (mul_eq_zero.mp hm).resolve_left (fun ht => hn (by simp [ht]))

lemma fiber_bound [Fintype F] [Fintype K] {a b : K} (ha : a ≠ 0) (t : F) :
    (sel fun x => d.π (a*x+b) = t).card ≤ Fintype.card F := by
  classical
  let f : Finset K := sel fun x => d.π (a*x+b) = t
  change f.card ≤ _
  by_cases hf : f.Nonempty
  · obtain ⟨u, hu⟩ := hf
    have hker (x : f) : ∃ v, algebraMap F K v = a*(x.val-u) := by
      apply d.ker
      have hx := (mem_sel (P := fun x => d.π (a*x+b) = t)).mp x.property
      have hu' := (mem_sel (P := fun x => d.π (a*x+b) = t)).mp hu
      rw [show a*(x.val-u) = (a*x.val+b) - (a*u+b) by ring, map_sub, hx, hu', sub_self]
    choose g hg using hker
    rw [← Fintype.card_coe]
    apply Fintype.card_le_of_injective g
    intro x y he
    have h := (hg x).symm.trans ((congrArg (algebraMap F K) he).trans (hg y))
    exact Subtype.ext (sub_left_injective (mul_left_cancel₀ ha h))
  · simp [Finset.not_nonempty_iff_eq_empty.mp hf]

noncomputable def val (k : Bool → F) (r : Point K) : F :=
  d.π (r.2.2 - r.2.1 * d.lift (k (!r.1))) +
    if r.1 then d.π (d.lift (k false) * d.lift (k true)) else 0

def sg (i : Bool) (w : F) : F := if i then -w else w

lemma sg_sg (i : Bool) (w : F) : sg i (sg i w) = w := by cases i <;> simp [sg]

def mem (b : Color F) (r : Point K) : Prop := d.π r.2.1 = b.1 r.1 ∧ d.val b.1 r = sg r.1 b.2

noncomputable def labels (r s : Point K) (i : Bool) : F := if i = r.1 then d.π r.2.1 else d.π s.2.1

noncomputable def tag (r s : Point K) : Color F := (d.labels r s, sg r.1 (d.val (d.labels r s) r))

lemma label_inj {r s : Point K} (hs : r.1 ≠ s.1) {k k' : Bool → F}
    (h₁ : k r.1 = k' r.1) (h₂ : k s.1 = k' s.1) : k = k' := by
  funext i
  have hi : i = r.1 ∨ i = s.1 := by
    cases i <;> cases hr : r.1 <;> cases hu : s.1 <;> simp_all
  rcases hi with h | h <;> subst i <;> assumption

lemma eq_color {b b' : Color F} {r : Point K} (h : b.1 = b'.1)
    (hr : d.mem b r) (hr' : d.mem b' r) : b = b' := by
  apply Prod.ext h
  have hv := hr.2.symm.trans ((congrArg (fun f => d.val f r) h).trans hr'.2)
  simpa only [sg_sg] using congrArg (sg r.1) hv

lemma val_sum {b : Bool → F} {r s : Point K} (hside : r.1 ≠ s.1)
    (hr : d.π r.2.1 = b r.1) (hs : d.π s.2.1 = b s.1) :
    d.val b r + d.val b s = d.π (r.2.2+s.2.2-r.2.1*s.2.1) := by
  have hn : (!r.1) = s.1 := by cases h : r.1 <;> cases h' : s.1 <;> simp_all
  have hn' : (!s.1) = r.1 := by cases h : r.1 <;> cases h' : s.1 <;> simp_all
  have hh := d.ker_prod (x := r.2.1-d.lift (b r.1)) (y := s.2.1-d.lift (b s.1))
    (by rw [map_sub, d.pi_lift, hr, sub_self]) (by rw [map_sub, d.pi_lift, hs, sub_self])
  rw [show r.2.2+s.2.2-r.2.1*s.2.1 =
    (r.2.2-r.2.1*d.lift (b s.1)) + (s.2.2-s.2.1*d.lift (b r.1)) +
    d.lift (b r.1)*d.lift (b s.1) - (r.2.1-d.lift (b r.1))*(s.2.1-d.lift (b s.1)) by ring,
    map_sub, hh, sub_zero, map_add, map_add]
  unfold val
  rw [hn, hn']
  cases h : r.1 <;> cases h' : s.1 <;> simp_all [mul_comm] <;> ring

lemma tag_mem {r s : Point K} (hside : r.1 ≠ s.1)
    (h : d.π (r.2.2+s.2.2-r.2.1*s.2.1) = 0) :
    d.mem (d.tag r s) r ∧ d.mem (d.tag r s) s := by
  have hr : d.π r.2.1 = d.labels r s r.1 := by simp [labels]
  have hs : d.π s.2.1 = d.labels r s s.1 := by simp [labels, hside.symm]
  refine ⟨⟨hr, (sg_sg _ _).symm⟩, ⟨hs, ?_⟩⟩
  have hv := (d.val_sum hside hr hs).trans h
  have hn : sg s.1 (sg r.1 (d.val (d.labels r s) r)) = -d.val (d.labels r s) r := by
    cases hr : r.1 <;> cases hs : s.1 <;> simp_all [sg]
  change _ = sg s.1 (sg r.1 _)
  rw [hn]
  exact eq_neg_of_add_eq_zero_right hv

lemma tag_mem_inc {r s : Point K} (h : inc r s) :
    d.mem (d.tag r s) r ∧ d.mem (d.tag r s) s :=
  d.tag_mem h.1 (by rw [h.2, sub_self, map_zero])

lemma tag_eq {b : Color F} {r s : Point K} (hside : r.1 ≠ s.1)
    (hr : d.mem b r) (hs : d.mem b s) : b = d.tag r s := by
  apply d.eq_color (r := r)
  · apply label_inj hside
    · simpa [tag, labels] using hr.1.symm
    · simpa [tag, labels, hside.symm] using hs.1.symm
  · exact hr
  · exact ⟨by simp [tag, labels], (sg_sg _ _).symm⟩

lemma residual {b : Color F} {r s : Point K} (hside : r.1 ≠ s.1)
    (hr : d.mem b r) (hs : d.mem b s) : d.π (r.2.2+s.2.2-r.2.1*s.2.1) = 0 := by
  rw [← d.val_sum hside hr.1 hs.1, hr.2, hs.2]
  cases h : r.1 <;> cases h' : s.1 <;> simp_all [sg]

lemma compare {b : Color F} {r s : Point K} (hside : r.1 = s.1)
    (hr : d.mem b r) (hs : d.mem b s) :
    d.π (r.2.2-s.2.2) = d.π ((r.2.1-s.2.1)*d.lift (b.1 (!r.1))) := by
  have h := hr.2.trans ((congrArg (fun i => sg i b.2) hside).trans hs.2.symm)
  unfold val at h
  rw [← hside] at h
  have h' := add_right_cancel h
  simp only [sub_mul, map_sub] at h' ⊢
  linear_combination h'

lemma share_unique {b c : Color F} {r s : Point K} (halign : ¬ align r s)
    (hr : d.mem b r) (hs : d.mem b s) (hr' : d.mem c r) (hs' : d.mem c s) : b = c := by
  by_cases h : r.1 = s.1
  · have hne : r.2.1-s.2.1 ≠ 0 := sub_ne_zero.mpr (fun hh => halign ⟨h, hh⟩)
    have hker : d.π (r.2.1-s.2.1) = 0 := by rw [map_sub, hr.1, hs.1, h, sub_self]
    have he := (d.compare h hr hs).symm.trans (d.compare h hr' hs')
    have hm : d.π ((r.2.1-s.2.1)*(d.lift (b.1 (!r.1))-d.lift (c.1 (!r.1)))) = 0 := by
      rw [mul_sub, map_sub, he, sub_self]
    have hh := d.mul_eq_zero_of_ker hker hne hm
    rw [map_sub, d.pi_lift, d.pi_lift, sub_eq_zero] at hh
    exact d.eq_color (label_inj (nb_side r (0 : K)) (hr.1.symm.trans hr'.1) hh) hr hr'
  · exact (d.tag_eq h hr hs).trans (d.tag_eq h hr' hs').symm

lemma blob_one {b : Color F} {r : Point K} (hr : ¬ d.mem b r) {t u : K}
    (ht : d.mem b (nb r t)) (hu : d.mem b (nb r u)) : t = u := by
  by_contra hne
  have ht' : d.π t = b.1 (!r.1) := ht.1
  have hu' : d.π u = b.1 (!r.1) := hu.1
  have hker : d.π (t-u) = 0 := by rw [map_sub, ht', hu', sub_self]
  have he := d.compare (r := nb r t) (s := nb r u) rfl ht hu
  change d.π (r.2.1*t-r.2.2-(r.2.1*u-r.2.2)) = d.π ((t-u)*d.lift (b.1 (!(!r.1)))) at he
  rw [Bool.not_not, show r.2.1*t-r.2.2-(r.2.1*u-r.2.2) = (t-u)*r.2.1 by ring] at he
  have hh : d.π ((t-u)*(r.2.1-d.lift (b.1 r.1))) = 0 := by rw [mul_sub, map_sub, he, sub_self]
  have hk := d.mul_eq_zero_of_ker hker (sub_ne_zero.mpr hne) hh
  rw [map_sub, d.pi_lift, sub_eq_zero] at hk
  have hb := d.tag_mem_inc (inc_nb r t)
  apply hr
  have heq : b = d.tag r (nb r t) := d.eq_color
    (label_inj (nb_side r t) (hk.symm.trans hb.1.1) (ht.1.symm.trans hb.2.1)) ht hb.2
  rw [heq]
  exact hb.1

lemma nb_mem {b : Color F} {r : Point K} (hr : d.mem b r) : d.mem b (nb r (d.lift (b.1 (!r.1)))) := by
  let t := d.lift (b.1 (!r.1))
  have hb := d.tag_mem_inc (inc_nb r t)
  have heq : b = d.tag r (nb r t) := d.eq_color
    (label_inj (nb_side r t) (hr.1.symm.trans hb.1.1) (by
      have hh : d.π t = (d.tag r (nb r t)).1 (!r.1) := hb.2.1
      rwa [d.pi_lift] at hh)) hr hb.1
  rw [← heq] at hb
  exact hb.2

lemma mem_exists (b : Color F) (i : Bool) : ∃ r : Point K, r.1 = i ∧ d.mem b r := by
  let x := d.lift (b.1 i)
  let v := if i then d.π (d.lift (b.1 false)*d.lift (b.1 true)) else 0
  refine ⟨(i,x,x*d.lift (b.1 (!i)) + d.lift (sg i b.2-v)), rfl, d.pi_lift _, ?_⟩
  change d.π (x*d.lift (b.1 (!i)) + d.lift (sg i b.2-v) - x*d.lift (b.1 (!i))) + v = sg i b.2
  rw [add_sub_cancel_left, d.pi_lift, sub_add_cancel]

end Projection

lemma projection_of_card {F K : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
    (h : Fintype.card K = Fintype.card F ^ 2) : Nonempty (Projection F K) := by
  classical
  have hsurj : ¬ Function.Surjective (algebraMap F K) := by
    intro hs
    have hh := Fintype.card_le_of_surjective _ hs
    rw [h, pow_two] at hh
    have hq : 1 < Fintype.card F := Fintype.one_lt_card
    nlinarith
  obtain ⟨z, hz⟩ : ∃ z : K, ¬ ∃ a : F, algebraMap F K a = z := by
    by_contra! hh
    exact hsurj hh
  let f : F × F → K := fun xy => algebraMap F K xy.1 + algebraMap F K xy.2 * z
  have hi : Function.Injective f := by
    intro x y he
    have hh : algebraMap F K (x.2-y.2) * z = algebraMap F K (y.1-x.1) := by
      simp only [map_sub]
      change algebraMap F K x.1 + algebraMap F K x.2*z = algebraMap F K y.1 + algebraMap F K y.2*z at he
      linear_combination he
    have hxy : x.2 = y.2 := by
      by_contra hne
      have hn : algebraMap F K (x.2-y.2) ≠ 0 := (map_ne_zero (algebraMap F K)).mpr (sub_ne_zero.mpr hne)
      apply hz
      refine ⟨(y.1-x.1)/(x.2-y.2), ?_⟩
      rw [map_div₀, div_eq_iff hn, mul_comm, hh]
    have hxx : x.1 = y.1 := (algebraMap F K).injective (by simpa [f, hxy] using he)
    exact Prod.ext hxx hxy
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi, by simp [h, pow_two]⟩)
  have he (x : F × F) : e x = f x := rfl
  have hadd (x y : F × F) : f (x+y) = f x+f y := by
    simp only [f, Prod.fst_add, Prod.snd_add, map_add]
    ring
  have hsmul (a : F) (x : F × F) : f (a • x) = a • f x := by
    change algebraMap F K (a*x.1) + algebraMap F K (a*x.2)*z = a • f x
    simp only [f, map_mul, Algebra.smul_def]
    ring
  let π : K →ₗ[F] F :=
    { toFun := fun x => (e.symm x).2
      map_add' := fun x y => by
        have hh : e.symm (x+y) = e.symm x + e.symm y := by
          apply e.injective
          rw [Equiv.apply_symm_apply, he, hadd, ← he, ← he, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        rw [hh, Prod.snd_add]
      map_smul' := fun a x => by
        have hh : e.symm (a • x) = a • e.symm x := by
          apply e.injective
          rw [Equiv.apply_symm_apply, he, hsmul, ← he, Equiv.apply_symm_apply]
        rw [hh, Prod.smul_snd, RingHom.id_apply] }
  have herr : e ((0 : F), (1 : F)) = z := by simp [he, f]
  refine ⟨⟨π, z, ?_, ?_⟩⟩
  · change (e.symm z).2 = 1
    rw [← herr, Equiv.symm_apply_apply]
  · intro x hx
    refine ⟨(e.symm x).1, ?_⟩
    have he' := e.apply_symm_apply x
    change (e.symm x).2 = 0 at hx
    rwa [he, show f (e.symm x) = algebraMap F K (e.symm x).1 by simp [f, hx]] at he'

section Pad
variable {F K : Type} [Field K]

noncomputable def cloud (L : ℕ) (b : Color F) : Finset (Vert F K L) :=
  univ.map ⟨fun j => Sum.inr (b,j), fun _ _ h => congrArg Prod.snd (Sum.inr.inj h)⟩

noncomputable def edge (L : ℕ) (b : Color F) (r s : Point K) : Finset (Vert F K L) := by
  classical
  exact insert (Sum.inl r) (insert (Sum.inl s) (cloud L b))

@[simp] lemma in_cloud {L : ℕ} {b : Color F} {x : Vert F K L} :
    x ∈ cloud L b ↔ ∃ j : Fin L, x = Sum.inr (b,j) := by
  rw [cloud, mem_map]
  constructor
  · rintro ⟨j,_,hj⟩
    exact ⟨j,hj.symm⟩
  · rintro ⟨j,rfl⟩
    exact ⟨j,mem_univ _,rfl⟩

@[simp] lemma in_edge_l {L : ℕ} {b : Color F} {r s x : Point K} :
    Sum.inl x ∈ edge L b r s ↔ x = r ∨ x = s := by
  classical
  simp [edge]

@[simp] lemma in_edge_r {L : ℕ} {b b' : Color F} {j : Fin L} {r s : Point K} :
    Sum.inr (b',j) ∈ edge L b r s ↔ b' = b := by
  classical
  simp [edge]

lemma card_edge {L : ℕ} {b : Color F} {r s : Point K} (hi : inc r s) : (edge L b r s).card = L+2 := by
  classical
  have hn : r ≠ s := fun h => hi.1 (congrArg Prod.fst h)
  have hn' : (Sum.inl r : Vert F K L) ∉ insert (Sum.inl s) (cloud L b) := by simp [hn]
  have hs : (Sum.inl s : Vert F K L) ∉ cloud L b := by simp
  unfold edge
  rw [card_insert_of_notMem hn', card_insert_of_notMem hs, cloud, card_map, card_univ, Fintype.card_fin]

variable (M : Color F → Point K → Prop)

def pads (L : ℕ) : Set (Finset (Vert F K L)) :=
  { e | ∃ b r s, inc r s ∧ M b r ∧ M b s ∧ e = edge L b r s }

lemma pads_card {L : ℕ} {e : Finset (Vert F K L)} (he : e ∈ pads M L) : e.card = L+2 := by
  obtain ⟨b,r,s,h,_,_,rfl⟩ := he
  exact card_edge h

variable {L : ℕ}

lemma pad_adj_base (cov : ∀ r s, inc r s → ∃ b, M b r ∧ M b s)
    {r s : Point K} : (sh (pads M L)).Adj (.inl r) (.inl s) ↔ inc r s := by
  rw [sh_adj]
  constructor
  · rintro ⟨hne,e,⟨b,r',s',hi,_,_,rfl⟩,hr,hs⟩
    simp only [in_edge_l] at hr hs
    rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
    · exact False.elim (hne rfl)
    · exact hi
    · exact inc_symm hi
    · exact False.elim (hne rfl)
  · intro h
    obtain ⟨b,hb,hb'⟩ := cov r s h
    exact ⟨fun he => h.1 (congrArg Prod.fst (Sum.inl.inj he)), edge L b r s,
      ⟨b,r,s,h,hb,hb',rfl⟩, in_edge_l.mpr (Or.inl rfl), in_edge_l.mpr (Or.inr rfl)⟩

lemma pad_mv_base (cov : ∀ r s, inc r s → ∃ b, M b r ∧ M b s)
    {r s : Point K} : mv (sh (pads M L)) (.inl r) (.inl s) ↔ r = s ∨ inc r s := by
  simp [mv, pad_adj_base M cov]

lemma pad_adj_blob (touch : ∀ b r, M b r → ∃ s, inc r s ∧ M b s)
    {b : Color F} {j : Fin L} {r : Point K} :
    (sh (pads M L)).Adj (.inr (b,j)) (.inl r) ↔ M b r := by
  rw [sh_adj]
  constructor
  · rintro ⟨_,e,⟨b',p,s,_,hp,hs,rfl⟩,h,hr⟩
    obtain rfl := in_edge_r.mp h
    rcases in_edge_l.mp hr with rfl | rfl <;> assumption
  · intro h
    obtain ⟨s,hi,hs⟩ := touch b r h
    exact ⟨by simp, edge L b r s, ⟨b,r,s,hi,h,hs,rfl⟩, in_edge_r.mpr rfl, in_edge_l.mpr (Or.inl rfl)⟩

lemma pad_mv_blob (touch : ∀ b r, M b r → ∃ s, inc r s ∧ M b s)
    {b : Color F} {j : Fin L} {r : Point K} : mv (sh (pads M L)) (.inr (b,j)) (.inl r) ↔ M b r := by
  simp [mv, pad_adj_blob M touch]

lemma pad_mv_symm {x y : Vert F K L} (h : mv (sh (pads M L)) x y) : mv (sh (pads M L)) y x :=
  h.elim (fun he => Or.inl he.symm) (fun ha => Or.inr ha.symm)

lemma blob_blob {b b' : Color F} {j j' : Fin L}
    (h : mv (sh (pads M L)) (.inr (b,j)) (.inr (b',j'))) : b = b' := by
  rcases h with h | h
  · exact congrArg Prod.fst (Sum.inr.inj h)
  · obtain ⟨_,e,⟨c,r,s,_,_,_,rfl⟩,hb,hb'⟩ := sh_adj.mp h
    exact (in_edge_r.mp hb).trans (in_edge_r.mp hb').symm

lemma pads_conn (cov : ∀ r s, inc r s → ∃ b, M b r ∧ M b s)
    (touch : ∀ b r, M b r → ∃ s, inc r s ∧ M b s)
    (exists_mem : ∀ b, ∃ r, M b r) : (sh (pads M L)).Connected := by
  let G := sh (pads M L)
  have base_adj {r s : Point K} (h : inc r s) : G.Reachable (.inl r) (.inl s) :=
    (pad_adj_base M cov |>.mpr h).reachable
  have same_non {r s : Point K} (hside : r.1 = s.1) (hx : r.2.1 ≠ s.2.1) : G.Reachable (.inl r) (.inl s) := by
    let t := (r.2.2-s.2.2)/(r.2.1-s.2.1)
    refine (base_adj (inc_nb r t)).trans (base_adj (inc_symm ?_))
    refine ⟨by rw [← hside]; exact nb_side r t, ?_⟩
    change s.2.2 + (r.2.1*t-r.2.2) = s.2.1*t
    have ht : t*(r.2.1-s.2.1) = r.2.2-s.2.2 := div_mul_cancel₀ _ (sub_ne_zero.mpr hx)
    linear_combination ht
  have same {r s : Point K} (hside : r.1 = s.1) : G.Reachable (.inl r) (.inl s) := by
    by_cases hx : r.2.1 = s.2.1
    · let p : Point K := (r.1,r.2.1+1,0)
      have hn : r.2.1 ≠ p.2.1 := by simp [p]
      exact (same_non (r := r) (s := p) rfl hn).trans (same_non (r := p) (s := s) hside (fun h => hn (hx.trans h.symm)))
    · exact same_non hside hx
  let root : Point K := (false,0,0)
  have to_root (x : Vert F K L) : G.Reachable x (.inl root) := by
    have base_root (r : Point K) : G.Reachable (.inl r) (.inl root) := by
      by_cases h : r.1 = root.1
      · exact same h
      · have hn : (nb r (0 : K)).1 = root.1 := by cases hr : r.1 <;> simp_all [root, nb]
        exact (base_adj (inc_nb r 0)).trans (same hn)
    rcases x with r | ⟨b,j⟩
    · exact base_root r
    · obtain ⟨r,hr⟩ := exists_mem b
      exact ((pad_adj_blob M touch).mpr hr).reachable.trans (base_root r)
  exact { preconnected := fun x y => (to_root x).trans (to_root y).symm, nonempty := ⟨.inl root⟩ }

end Pad

namespace Projection
variable {F K : Type} [Field F] [Field K] [Algebra F K] (d : Projection F K)

lemma cover (r s : Point K) (h : inc r s) : ∃ b, d.mem b r ∧ d.mem b s := ⟨_, d.tag_mem_inc h⟩
lemma touch (b : Color F) (r : Point K) (h : d.mem b r) : ∃ s, inc r s ∧ d.mem b s := ⟨_, inc_nb _ _, d.nb_mem h⟩

abbrev graph (L : ℕ) := sh (pads d.mem L)

def goodPoint (L : ℕ) (c : Vert F K L) (r : Point K) : Prop :=
  ¬ mv (d.graph L) c (.inl r) ∧ (match c with | .inl a => ¬ align r a | .inr _ => True)

def shares {L : ℕ} (c : Vert F K L) (r : Point K) (b : Color F) : Prop :=
  match c with
  | .inl a => d.mem b r ∧ d.mem b a
  | .inr _ => False

def hits {L : ℕ} (r : Point K) (c : Vert F K L) (t : K) : Prop :=
  match c with
  | .inl a => mv (d.graph L) (.inl a) (.inl (nb r t)) ∨ align (nb r t) a
  | .inr (b,_) => ¬ d.mem b r ∧ d.mem b (nb r t)

def risks {L : ℕ} (r : Point K) (c : Vert F K L) (t : K) : Prop :=
  match c with
  | .inl a => if a.1 = r.1 then a.2.1 ≠ r.2.1 ∧ d.π ((r.2.1-a.2.1)*t+(a.2.2-r.2.2)) = 0
    else d.π t = d.π a.2.1
  | .inr _ => False

lemma hit_bound [Fintype K] {L : ℕ} (r : Point K) (c : Vert F K L) (hc : c ≠ .inl r) :
    (sel (d.hits r c)).card ≤ 2 := by
  rcases c with a | ⟨b,j⟩
  · let P := fun t => mv (d.graph L) (.inl a) (.inl (nb r t))
    change (sel (fun t => P t ∨ align (nb r t) a)).card ≤ 1+1
    apply two_sel _ _ 1 1
    · apply Finset.card_le_one.mpr
      intro t ht u hu
      apply catch_one (fun he => hc (congrArg Sum.inl he))
      · exact (pad_mv_base _ d.cover).mp ((mem_sel (P := P)).mp ht)
      · exact (pad_mv_base _ d.cover).mp ((mem_sel (P := P)).mp hu)
    · apply Finset.card_le_one.mpr
      intro t ht u hu
      exact (mem_sel.mp ht).2.trans (mem_sel.mp hu).2.symm
  · apply (Finset.card_le_one.mpr ?_).trans (by omega)
    intro t ht u hu
    have ht' : ¬ d.mem b r ∧ d.mem b (nb r t) := (mem_sel (P := d.hits r (.inr (b,j)))).mp ht
    have hu' : ¬ d.mem b r ∧ d.mem b (nb r u) := (mem_sel (P := d.hits r (.inr (b,j)))).mp hu
    exact d.blob_one ht'.1 ht'.2 hu'.2

lemma risk_bound [Fintype F] [Fintype K] {L : ℕ} (r : Point K) (c : Vert F K L) :
    (sel (d.risks r c)).card ≤ Fintype.card F := by
  rcases c with a | ⟨b,j⟩
  · change (sel (fun t => d.risks r (.inl a : Vert F K L) t)).card ≤ _
    by_cases hs : a.1 = r.1
    · by_cases hx : a.2.1 = r.2.1
      · have he : sel (d.risks r (.inl a : Vert F K L)) = ∅ := by ext t; simp [risks, hs, hx]
        simp [he]
      · refine (Finset.card_le_card ?_).trans (d.fiber_bound (b := a.2.2-r.2.2) (sub_ne_zero.mpr (Ne.symm hx)) 0)
        intro t ht
        simpa [risks, hs, hx] using ht
    · simpa [risks, hs] using d.fiber_bound (a := (1:K)) (b := 0) one_ne_zero (d.π a.2.1)
  · have he : sel (d.risks r (.inr (b,j))) = ∅ := by ext t; simp [risks]
    simp [he]

lemma block_bound [Fintype F] [Fintype K] (r : Point K) (b : Color F) :
    (sel (d.mem b ∘ nb r)).card ≤ Fintype.card F := by
  have h := d.fiber_bound (a := (1:K)) (b := 0) one_ne_zero (b.1 (!r.1))
  simp only [one_mul, add_zero] at h
  exact (Finset.card_le_card (fun t ht => mem_sel.mpr ((mem_sel (P := d.mem b ∘ nb r)).mp ht).1)).trans h

lemma share_step {L : ℕ} (r : Point K) (c : Vert F K L) (t : K) (b : Color F)
    (h : d.shares c (nb r t) b) : d.risks r c t ∨ b = d.tag r (nb r t) := by
  rcases c with a | p
  · change d.mem b (nb r t) ∧ d.mem b a at h
    by_cases hs : a.1 = r.1
    · by_cases hx : a.2.1 = r.2.1
      · right
        have hb := d.tag_mem_inc (inc_nb r t)
        apply d.eq_color (r := nb r t) _ h.1 hb.2
        apply label_inj (nb_side r t) _ (h.1.1.symm.trans hb.2.1)
        have ha := h.2.1
        rw [hs, hx] at ha
        exact ha.symm.trans hb.1.1
      · left
        simp only [risks, if_pos hs]
        refine ⟨hx, ?_⟩
        have hr := d.residual (r := a) (s := nb r t) (by rw [hs]; exact nb_side r t) h.2 h.1
        change d.π (a.2.2+(r.2.1*t-r.2.2)-a.2.1*t) = 0 at hr
        convert hr using 2; ring
    · left
      have he : a.1 = (nb r t).1 := by cases ha : a.1 <;> cases hr : r.1 <;> simp_all [nb]
      simp only [risks, if_neg hs]
      have h1 : d.π t = b.1 (nb r t).1 := h.1.1
      exact h1.trans ((congrArg b.1 he.symm).trans h.2.1.symm)
  · exact False.elim h

lemma keep_step {L : ℕ} (r : Point K) (c c' : Vert F K L) (t : K)
    (hc : d.goodPoint L c r) (hm : mv (d.graph L) c c') (hh : ¬ d.hits r c' t)
    (hs : ∀ b, d.shares c r b → ¬ d.mem b (nb r t)) : d.goodPoint L c' (nb r t) := by
  rcases c' with a | ⟨b,j⟩
  · exact ⟨fun h => hh (Or.inl h), fun h => hh (Or.inr h)⟩
  · refine ⟨?_, trivial⟩
    intro h
    have ht : d.mem b (nb r t) := (pad_mv_blob _ d.touch).mp h
    by_cases hr : d.mem b r
    · rcases c with x | ⟨b',j'⟩
      · have hx : d.mem b x := (pad_mv_blob _ d.touch).mp (pad_mv_symm _ hm)
        exact hs b ⟨hr,hx⟩ ht
      · have he : b' = b := blob_blob _ hm
        subst b'
        exact hc.1 ((pad_mv_blob _ d.touch).mpr hr)
    · exact hh ⟨hr,ht⟩

noncomputable def arena [Fintype K] (L : ℕ) : Arena (Vert F K L) (Point K) K (Color F) where
  base := Sum.inl
  nb := nb
  allowed := mv (d.graph L)
  keep := d.goodPoint L
  block := d.mem
  shared := d.shares
  hit := d.hits
  risk := d.risks
  extra := fun r t => d.tag r (nb r t)
  step r t := (pad_mv_base _ d.cover).mpr (Or.inr (inc_nb r t))
  guard _ _ hc := hc.1
  hit_count := d.hit_bound
  one := by
    intro r c hc a b ha hb
    rcases c with x | y
    · exact d.share_unique hc.2 ha.1 ha.2 hb.1 hb.2
    · exact False.elim ha
  share_next := d.share_step
  keep_next := d.keep_step

lemma conn {L : ℕ} : (d.graph L).Connected :=
  pads_conn _ d.cover d.touch (fun b => (d.mem_exists b false).imp (fun _ h => h.2))

lemma lower [Fintype F] [Fintype K] {L D R : ℕ} (hL : 0 < L)
    (hR : Fintype.card F ≤ 4*R) (hRp : 0 < R)
    (hnum : ∀ m < D, 6*m+R*Fintype.card F < Fintype.card K) : D ≤ cn (d.graph L) := by
  classical
  unfold cn
  apply le_csInf (some_win (d.graph L))
  rintro m ⟨c,hw⟩
  by_contra! hm
  let b : Color F := (fun _ => 0, 0)
  let j : Fin L := ⟨0,hL⟩
  let r : Point K := (false,d.z,0)
  let c' : Fin m → Vert F K L := fun _ => .inr (b,j)
  have hnot : ¬ d.mem b r := by
    intro h
    have he : d.π d.z = 0 := h.1
    rw [d.pz] at he
    exact one_ne_zero he
  have hg : (d.arena L).good R c' r := by
    refine ⟨fun _ => ⟨?_, trivial⟩, ∅, by simp, fun i b' h => False.elim h⟩
    exact fun h => hnot ((pad_mv_blob _ d.touch).mp h)
  obtain ⟨s,hs⟩ := win_any d.conn c c' hw (.inl r)
  exact (d.arena L).no_cap rfl d.block_bound d.risk_bound hR hRp (hnum m hm) s c' r hg hs

end Projection

lemma enough (p m : ℕ) (hm : m < p^2/16) : 6*m+(p/2)*p < p^2 := by
  have h1 := Nat.mul_le_mul_right p (show 2*(p/2) ≤ p by omega)
  rw [mul_assoc] at h1
  have h2 : 16*m < p^2 := by omega
  rw [← pow_two] at h1
  omega

lemma numerical (C : ℝ) (hC : 0 < C) (p : ℕ) (hpn : 8 ≤ p) (hp : 2048*C^2 < p)
    {L q : ℕ} (hL : L = p^4) (hq : q = 2*L+p^3*L) :
    C*Real.sqrt ((q : ℝ)/(L+2 : ℕ)) < ((p^2/16 : ℕ) : ℝ) := by
  have hl : 0 < L := by rw [hL]; positivity
  have hpR : (8 : ℝ) ≤ p := by exact_mod_cast hpn
  have hpRP : (0 : ℝ) < p := by positivity
  have hlR : (L : ℝ) = (p : ℝ)^4 := by exact_mod_cast hL
  have hqR : (q : ℝ) = 2*L+(p : ℝ)^3*L := by exact_mod_cast hq
  have hrat : (q : ℝ)/(L+2 : ℕ) ≤ 2*(p : ℝ)^3 := by
    push_cast
    apply (div_le_iff₀ (by positivity)).mpr
    have hp3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8) hpR 3
    have h3 : (2 : ℝ) ≤ (p : ℝ)^3 := by norm_num at hp3; linarith
    rw [hqR]
    nlinarith [mul_nonneg (sub_nonneg.mpr h3) (show (0:ℝ) ≤ L by positivity)]
  have hs := Real.sq_sqrt (show 0 ≤ (q : ℝ)/(L+2 : ℕ) by positivity)
  have hlo : p^2 ≤ 32*(p^2/16) := by
    have hh : 64 ≤ p^2 := by nlinarith
    omega
  have hloR : (p : ℝ)^2 ≤ 32 * ((p^2/16 : ℕ) : ℝ) := by exact_mod_cast hlo
  by_contra! hbad
  have hle : (p : ℝ)^2/32 ≤ C*Real.sqrt ((q : ℝ)/(L+2 : ℕ)) := by linarith
  have hle2 := mul_le_mul hle hle (by positivity) (by positivity)
  have h1 : (p : ℝ)^4 ≤ 1024*C^2*((q : ℝ)/(L+2 : ℕ)) := by nlinarith [congrArg (fun x => C^2*x) hs]
  have h2 : (p : ℝ)^4 ≤ 2048*C^2*(p : ℝ)^3 := by
    have hh := mul_le_mul_of_nonneg_left hrat (show 0 ≤ 1024*C^2 by positivity)
    nlinarith
  have h3 := mul_lt_mul_of_pos_right hp (show (0 : ℝ) < (p : ℝ)^3 by positivity)
  nlinarith

end OMA.Hyper
open OMA.Hyper

set_option maxHeartbeats 4000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2307_15512.main) := by
  classical
  rintro ⟨C, hC, h⟩
  have h' (n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) (H : Set (Finset (Fin n)))
      (hu : ∀ e ∈ H, e.card = k) (hc : (sh H).Connected) :
      (cn (sh H) : ℝ) ≤ C * Real.sqrt ((n : ℝ) / k) := by
    have hh := h n k hk hkn H hu hc
    change (↑(sInf (_ : Set ℕ)) : ℝ) ≤ _ at hh
    rw [← congr_win (sh H)]
    · exact hh
    · intro m s
      induction s with
      | zero => intros; rfl
      | succ s ih =>
        intro c r
        rw [cap]
        conv_lhs => whnf
        simp only [ih]
        rfl
  obtain ⟨N, hN⟩ := exists_nat_gt (2048*C^2 + 8)
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes N
  have hpR : (N : ℝ) ≤ p := by exact_mod_cast hpN
  have h8 : 8 ≤ p := by exact_mod_cast (show (8 : ℝ) ≤ p by nlinarith [sq_nonneg C])
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Fintype (GaloisField p 2) := Fintype.ofFinite _
  have hK : Fintype.card (GaloisField p 2) = p^2 := by rw [← Nat.card_eq_fintype_card, GaloisField.card p 2 (by omega)]
  have hF : Fintype.card (ZMod p) = p := ZMod.card p
  obtain ⟨d⟩ := projection_of_card (F := ZMod p) (K := GaloisField p 2) (by rw [hF, hK])
  let L := p^4
  let V := Vert (ZMod p) (GaloisField p 2) L
  let n := Fintype.card V
  have hcount : n = 2*L+p^3*L := by
    change Fintype.card (Vert (ZMod p) (GaloisField p 2) L) = _
    simp only [Vert, Point, Color, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_pi,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, hK, hF]
    dsimp [L]
    ring
  have hL : 0 < L := by dsimp [L]; positivity
  have hkn : L+2 ≤ n := by
    have hpos : 0 < p^3*L := by positivity
    rw [hcount]
    omega
  let f : V ≃ Fin n := Fintype.equivFin V
  let H := pads d.mem L
  let H' := remap f H
  let e := remap_iso f H
  have hcard : ∀ u ∈ H', Finset.card u = L+2 := by
    rintro u ⟨s,hs,rfl⟩
    rw [Finset.card_map]
    exact pads_card d.mem hs
  have lo : p^2/16 ≤ cn (sh H) := by
    apply d.lower (R := p/2) hL
    · rw [hF]; omega
    · omega
    · intro m hm
      rw [hF,hK]
      exact enough p m hm
  have hi := h' n (L+2) (by omega) hkn H' hcard (e.connected_iff.mp d.conn)
  rw [← iso_cn e] at hi
  have loR : ((p^2/16 : ℕ) : ℝ) ≤ cn (sh H) := by exact_mod_cast lo
  exact (not_lt_of_ge (loR.trans hi)) (numerical C hC p h8 (by linarith) rfl hcount)