import OMAStatements.S_mo_57763

/-
Proof for mo-57763: Restricted Versions of Hechler Forcing
-/

namespace OMA.P_mo_57763

open OMA.S_mo_57763

section PairingAndEncoding

private def pair2 (a b : Nat) : Nat :=
  2 ^ a * (2 * b + 1)

private theorem pair2_pos (a b : Nat) : 0 < pair2 a b := by
  unfold pair2
  exact Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)

private theorem pair2_inj {a₁ b₁ a₂ b₂ : Nat} (h : pair2 a₁ b₁ = pair2 a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  suffices key : ∀ s a₁ b₁ a₂ b₂, a₁ + a₂ ≤ s → pair2 a₁ b₁ = pair2 a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂ by
    exact key (a₁ + a₂) a₁ b₁ a₂ b₂ (Nat.le_refl _) h
  intro s
  induction s with
  | zero =>
    intro a₁ b₁ a₂ b₂ hle heq
    have ha1 : a₁ = 0 := by omega
    have ha2 : a₂ = 0 := by omega
    subst ha1; subst ha2
    simp only [pair2, Nat.pow_zero, Nat.one_mul] at heq
    exact ⟨rfl, by omega⟩
  | succ s ih =>
    intro a₁ b₁ a₂ b₂ hle heq
    cases a₁ with
    | zero =>
      cases a₂ with
      | zero =>
        simp only [pair2, Nat.pow_zero, Nat.one_mul] at heq
        exact ⟨rfl, by omega⟩
      | succ k₂ =>
        simp only [pair2, Nat.pow_zero, Nat.one_mul, Nat.pow_succ] at heq
        have hmod : (2 ^ k₂ * 2 * (2 * b₂ + 1)) % 2 = 0 := by
          rw [Nat.mul_assoc, Nat.mul_comm 2 (2 * b₂ + 1), ← Nat.mul_assoc]
          omega
        omega
    | succ k₁ =>
      cases a₂ with
      | zero =>
        simp only [pair2, Nat.pow_zero, Nat.one_mul, Nat.pow_succ] at heq
        have hmod : (2 ^ k₁ * 2 * (2 * b₁ + 1)) % 2 = 0 := by
          rw [Nat.mul_assoc, Nat.mul_comm 2 (2 * b₁ + 1), ← Nat.mul_assoc]
          omega
        omega
      | succ k₂ =>
        simp only [pair2, Nat.pow_succ] at heq
        have h1 : 2 ^ k₁ * 2 * (2 * b₁ + 1) = 2 * (2 ^ k₁ * (2 * b₁ + 1)) := by
          rw [Nat.mul_assoc, Nat.mul_comm 2 (2 * b₁ + 1), ← Nat.mul_assoc, Nat.mul_comm _ 2]
        have h2 : 2 ^ k₂ * 2 * (2 * b₂ + 1) = 2 * (2 ^ k₂ * (2 * b₂ + 1)) := by
          rw [Nat.mul_assoc, Nat.mul_comm 2 (2 * b₂ + 1), ← Nat.mul_assoc, Nat.mul_comm _ 2]
        rw [h1, h2] at heq
        have heq' : 2 ^ k₁ * (2 * b₁ + 1) = 2 ^ k₂ * (2 * b₂ + 1) := by omega
        rcases ih k₁ b₁ k₂ b₂ (by omega) heq' with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩

private def unpair1 : Nat → Nat
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 0 then unpair1 ((n + 1) / 2) + 1 else 0

private theorem unpair1_pair2 (a b : Nat) : unpair1 (pair2 a b) = a := by
  induction a generalizing b with
  | zero =>
    unfold pair2
    simp only [Nat.pow_zero, Nat.one_mul]
    rw [show 2 * b + 1 = 2 * b + 0 + 1 by omega]
    unfold unpair1
    have hmod : (2 * b + 0 + 1) % 2 ≠ 0 := by omega
    rw [if_neg hmod]
  | succ a ih =>
    have hpos : 0 < pair2 (a + 1) b := pair2_pos (a + 1) b
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    rw [hm]
    unfold unpair1
    have hdiv : pair2 (a + 1) b = 2 * pair2 a b := by
      unfold pair2
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 (2 * b + 1), ← Nat.mul_assoc, Nat.mul_comm _ 2]
    have hm' : pair2 (a + 1) b = m + 1 := hm
    have hmod : (m + 1) % 2 = 0 := by
      rw [← hm', hdiv]
      omega
    rw [if_pos hmod]
    have hhalf : (m + 1) / 2 = pair2 a b := by
      rw [← hm', hdiv]
      omega
    rw [hhalf, ih b]

private theorem pair2_ge_right (a b : Nat) : b ≤ pair2 a b := by
  unfold pair2
  have h1 : 1 ≤ 2 ^ a := Nat.pow_pos (by omega)
  calc b ≤ 2 * b + 1 := by omega
    _ = 1 * (2 * b + 1) := (Nat.one_mul _).symm
    _ ≤ 2 ^ a * (2 * b + 1) := Nat.mul_le_mul_right _ h1

private def stemEncode : Stem → Nat
  | [] => 0
  | a :: l => pair2 a (stemEncode l)

private theorem stemEncode_inj {s₁ s₂ : Stem} (h : stemEncode s₁ = stemEncode s₂) :
    s₁ = s₂ := by
  induction s₁ generalizing s₂ with
  | nil =>
    cases s₂ with
    | nil => rfl
    | cons b l₂ =>
      unfold stemEncode at h
      have hpos := pair2_pos b (stemEncode l₂)
      omega
  | cons a l₁ ih =>
    cases s₂ with
    | nil =>
      unfold stemEncode at h
      have hpos := pair2_pos a (stemEncode l₁)
      omega
    | cons b l₂ =>
      unfold stemEncode at h
      rcases pair2_inj h with ⟨rfl, hl⟩
      rw [ih hl]

end PairingAndEncoding

section CCCAndJechEquivalence

private theorem stemPrefix_refl (s : Stem) : StemPrefix s s :=
  ⟨[], (List.append_nil s).symm⟩

private theorem ptLe_supList_of_mem (f0 : Baire) (es : List Baire) {e : Baire} (he : e ∈ es) :
    PtLe e (supList f0 es) := by
  induction es with
  | nil => simp at he
  | cons x xs ih =>
    intro n
    simp only [List.mem_cons] at he
    cases he with
    | inl h =>
      subst h
      exact Nat.le_max_left _ _
    | inr h =>
      exact Nat.le_trans (ih h n) (Nat.le_max_right _ _)

private theorem ptLe_head_supList (f0 : Baire) (es : List Baire) :
    PtLe f0 (supList f0 es) := by
  induction es with
  | nil => exact fun _ => Nat.le_refl _
  | cons x xs ih =>
    intro n
    exact Nat.le_trans (ih n) (Nat.le_max_right _ _)

private theorem supList_ptLe (f0 : Baire) (es : List Baire) (g : Baire)
    (hf0 : PtLe f0 g) (hes : ∀ e ∈ es, PtLe e g) : PtLe (supList f0 es) g := by
  induction es with
  | nil => exact hf0
  | cons x xs ih =>
    intro n
    exact Nat.max_le.mpr ⟨hes x List.mem_cons_self n,
      ih (fun e he => hes e (List.mem_cons_of_mem x he)) n⟩

private theorem ptLe_jechToHechler {F : Baire → Prop} (hmax : ClosedUnderMax F)
    (p : JechCond F) {e : {f : Baire // F f}} (he : JechMem e p) :
    PtLe e.val (jechToHechler hmax p).bound := by
  cases he with
  | inl h =>
    subst h
    exact ptLe_head_supList _ _
  | inr h =>
    apply ptLe_supList_of_mem
    exact List.mem_map.mpr ⟨e, h, rfl⟩

private theorem jechToHechler_ptLe_bound {F : Baire → Prop} (hmax : ClosedUnderMax F)
    (p : JechCond F) (g : Baire) (hall : ∀ e, JechMem e p → PtLe e.val g) :
    PtLe (jechToHechler hmax p).bound g := by
  apply supList_ptLe
  · exact hall p.head (Or.inl rfl)
  · intro f hf
    rcases List.mem_map.mp hf with ⟨e, he, rfl⟩
    exact hall e (Or.inr he)

private theorem hechler_compat_same_stem {F : Baire → Prop} (hdir : IsDirected F)
    (s : Stem) (f g : Baire) (hf : F f) (hg : F g) :
    Compatible (HechlerLe (F := F)) ⟨s, f, hf⟩ ⟨s, g, hg⟩ := by
  rcases hdir f g hf hg with ⟨h, hh, hfh, hgh⟩
  refine ⟨⟨s, h, hh⟩, ?_, ?_⟩
  · refine ⟨stemPrefix_refl s, hfh, fun n hn1 hn2 => by dsimp only at hn1 hn2; omega⟩
  · refine ⟨stemPrefix_refl s, hgh, fun n hn1 hn2 => by dsimp only at hn1 hn2; omega⟩

private theorem hechler_antichain_countable {F : Baire → Prop} (hdir : IsDirected F)
    (A : HechlerCond F → Prop) (hA : IsAntichain (HechlerLe (F := F)) A) :
    ∃ enc : {p : HechlerCond F // A p} → Nat, Function.Injective enc := by
  refine ⟨fun p => stemEncode p.val.stem, fun p q hpq => ?_⟩
  have hstem : p.val.stem = q.val.stem := stemEncode_inj hpq
  by_contra hne
  have hne' : p.val ≠ q.val := fun h => hne (Subtype.ext h)
  rcases p with ⟨⟨sp, fp, hfp⟩, hpA⟩
  rcases q with ⟨⟨sq, fq, hfq⟩, hqA⟩
  dsimp only at hstem
  subst hstem
  exact hA ⟨sp, fp, hfp⟩ ⟨sp, fq, hfq⟩ hpA hqA hne'
    (hechler_compat_same_stem hdir sp fp fq hfp hfq)

private theorem jechToHechler_mono {F : Baire → Prop} (hmax : ClosedUnderMax F)
    {p q : JechCond F} (hqp : JechLe q p) :
    HechlerLe (jechToHechler hmax q) (jechToHechler hmax p) := by
  rcases hqp with ⟨hpref, hsub, hgt⟩
  refine ⟨hpref, ?_, ?_⟩
  · apply jechToHechler_ptLe_bound
    intro e he
    exact ptLe_jechToHechler hmax q (hsub e he)
  · intro n hn hlen
    change supList p.head.val (p.tail.map Subtype.val) n < q.stem[n]
    suffices key : ∀ (f0 : {f : Baire // F f}) (es : List {f : Baire // F f}),
        (JechMem f0 p) → (∀ e ∈ es, JechMem e p) →
        supList f0.val (es.map Subtype.val) n < q.stem[n] by
      exact key p.head p.tail (Or.inl rfl) (fun _ he => Or.inr he)
    intro f0 es hf0 hes
    induction es with
    | nil => exact hgt f0 hf0 n hn hlen
    | cons e es ih =>
      simp only [List.map_cons, supList, ptMax]
      exact Nat.max_lt.mpr ⟨hgt e (hes e List.mem_cons_self) n hn hlen,
        ih (fun x hx => hes x (List.mem_cons_of_mem e hx))⟩

private theorem jechToHechler_compat_iff {F : Baire → Prop} (hmax : ClosedUnderMax F)
    (p q : JechCond F) :
    Compatible (JechLe (F := F)) p q ↔
    Compatible (HechlerLe (F := F)) (jechToHechler hmax p) (jechToHechler hmax q) := by
  constructor
  · rintro ⟨r, hrp, hrq⟩
    exact ⟨jechToHechler hmax r, jechToHechler_mono hmax hrp, jechToHechler_mono hmax hrq⟩
  · rintro ⟨r, hrp, hrq⟩
    rcases hrp with ⟨hpref_p, hpt_p, hgt_p⟩
    rcases hrq with ⟨hpref_q, hpt_q, hgt_q⟩
    let r' : JechCond F := {
      stem := r.stem
      head := ⟨r.bound, r.bound_mem⟩
      tail := p.head :: p.tail ++ q.head :: q.tail
    }
    refine ⟨r', ?_, ?_⟩
    · refine ⟨hpref_p, ?_, ?_⟩
      · intro e he
        right
        apply List.mem_append_left
        cases he with
        | inl h => subst h; exact List.mem_cons_self
        | inr h => exact List.mem_cons_of_mem _ h
      · intro e he n hn hlen
        exact Nat.lt_of_le_of_lt (ptLe_jechToHechler hmax p he n) (hgt_p n hn hlen)
    · refine ⟨hpref_q, ?_, ?_⟩
      · intro e he
        right
        apply List.mem_append_right
        cases he with
        | inl h => subst h; exact List.mem_cons_self
        | inr h => exact List.mem_cons_of_mem _ h
      · intro e he n hn hlen
        exact Nat.lt_of_le_of_lt (ptLe_jechToHechler hmax q he n) (hgt_q n hn hlen)

private theorem jechToHechler_surj {F : Baire → Prop} (hmax : ClosedUnderMax F)
    (r : HechlerCond F) : ∃ p : JechCond F, jechToHechler hmax p = r := by
  refine ⟨⟨r.stem, ⟨r.bound, r.bound_mem⟩, []⟩, ?_⟩
  rcases r with ⟨s, b, hb⟩
  rfl

end CCCAndJechEquivalence

section DominatingRealsAndObstructions

private def buildStem (f : Baire) (start : Nat) : Nat → Stem
  | 0 => []
  | len + 1 => buildStem f start len ++ [f (start + len) + 1]

private theorem buildStem_length (f : Baire) (start len : Nat) :
    (buildStem f start len).length = len := by
  induction len with
  | zero => rfl
  | succ len ih =>
    simp only [buildStem, List.length_append, List.length_singleton, ih]

private theorem buildStem_getElem (f : Baire) (start len : Nat) (i : Nat) (hi : i < len) :
    (buildStem f start len)[i]'(by rw [buildStem_length]; exact hi) = f (start + i) + 1 := by
  induction len with
  | zero => omega
  | succ len ih =>
    simp only [buildStem]
    by_cases hilt : i < len
    · have h1 : i < (buildStem f start len).length := by rw [buildStem_length]; exact hilt
      rw [List.getElem_append_left h1]
      exact ih hilt
    · have hieq : i = len := by omega
      subst hieq
      have hlen : (buildStem f start i).length ≤ i := by rw [buildStem_length]; exact Nat.le_refl _
      rw [List.getElem_append_right hlen]
      have hsub : i - (buildStem f start i).length = 0 := by rw [buildStem_length]; omega
      simp [hsub]

private theorem bounded_no_generic_dominating {F : Baire → Prop} (b : Baire)
    (hb : ∀ f : Baire, F f → DomOn (fun _ => True) b f)
    (p : HechlerCond F) (N : Nat) :
    ∃ (q : HechlerCond F) (m : Nat) (hm : m < q.stem.length),
      HechlerLe q p ∧ N ≤ m ∧ q.stem[m] ≤ b m + 1 := by
  rcases hb p.bound p.bound_mem with ⟨Nf, hNf⟩
  let m := max N (max p.stem.length Nf)
  let extLen := m + 1 - p.stem.length
  let q : HechlerCond F := {
    stem := p.stem ++ buildStem p.bound p.stem.length extLen
    bound := p.bound
    bound_mem := p.bound_mem
  }
  have hm_lt : m < q.stem.length := by
    dsimp only [q]
    rw [List.length_append, buildStem_length]
    omega
  refine ⟨q, m, hm_lt, ?_, ?_, ?_⟩
  · refine ⟨⟨buildStem p.bound p.stem.length extLen, rfl⟩, fun _ => Nat.le_refl _, ?_⟩
    intro n hn hlen
    dsimp only [q] at hn ⊢
    rw [List.getElem_append_right hlen]
    have hsub : n - p.stem.length < extLen := by
      rw [List.length_append, buildStem_length] at hn
      omega
    rw [buildStem_getElem p.bound p.stem.length extLen (n - p.stem.length) hsub]
    have hadd : p.stem.length + (n - p.stem.length) = n := by omega
    rw [hadd]
    omega
  · exact Nat.le_max_left _ _
  · dsimp only [q]
    have hlen : p.stem.length ≤ m := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    rw [List.getElem_append_right hlen]
    have hsub : m - p.stem.length < extLen := by omega
    rw [buildStem_getElem p.bound p.stem.length extLen (m - p.stem.length) hsub]
    have hadd : p.stem.length + (m - p.stem.length) = m := by omega
    rw [hadd]
    have hmNf : Nf ≤ m := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    exact Nat.succ_le_succ (hNf m hmNf trivial)

private def diagBound (enum : Nat → Baire) : Baire
  | 0 => enum 0 0
  | n + 1 => max (diagBound enum n) (enum (n + 1) (n + 1))

private def diagColMax (enum : Nat → Baire) (n : Nat) : Nat → Nat
  | 0 => enum 0 n
  | k + 1 => max (diagColMax enum n k) (enum (k + 1) n)

private theorem le_diagColMax (enum : Nat → Baire) (n k i : Nat) (hi : i ≤ k) :
    enum i n ≤ diagColMax enum n k := by
  induction k with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    exact Nat.le_refl _
  | succ k ih =>
    cases Nat.lt_or_eq_of_le hi with
    | inl hlt =>
      exact Nat.le_trans (ih (Nat.lt_succ_iff.mp hlt)) (Nat.le_max_left _ _)
    | inr heq =>
      subst heq
      exact Nat.le_max_right _ _

private theorem countable_has_dominating_bound (F : Baire → Prop) (enum : Nat → Baire)
    (henum : ∀ f : Baire, F f → ∃ i : Nat, f = enum i) :
    ∃ b : Baire, ∀ f : Baire, F f → DomOn (fun _ => True) b f := by
  refine ⟨fun n => diagColMax enum n n, fun f hf => ?_⟩
  rcases henum f hf with ⟨i, rfl⟩
  refine ⟨i, fun n hn _ => le_diagColMax enum n n i hn⟩

private theorem countable_dense_no_dominating (P : Type) (p0 : P) (le : P → P → Prop)
    (d : BaireName P le) (D : Nat → P)
    (htrans : ∀ a b c : P, le a b → le b c → le a c)
    (hdense : ∀ p : P, ∃ i : Nat, le (D i) p) :
    ¬ ForcesDominating le d := by
  intro hdom
  let g : Baire := fun n =>
    Classical.choose (Classical.choose_spec (d.dense n (D (unpair1 n)))) + 1
  rcases hdom g p0 with ⟨q, N, _, hq⟩
  rcases hdense q with ⟨i, hiq⟩
  let n := pair2 i N
  have hnN : N ≤ n := pair2_ge_right i N
  have hni : unpair1 n = i := unpair1_pair2 i N
  let ex := d.dense n (D (unpair1 n))
  let r := Classical.choose ex
  let k := Classical.choose (Classical.choose_spec ex)
  have hrk : le r (D (unpair1 n)) ∧ d.decides n k r :=
    Classical.choose_spec (Classical.choose_spec ex)
  have hrD : le r (D i) := hni ▸ hrk.1
  have hrq : le r q := htrans r (D i) q hrD hiq
  have hgk : g n ≤ k := hq n k r hnN hrq hrk.2
  have hgk_eq : g n = k + 1 := rfl
  omega

private theorem dominating_on_subset {F : Baire → Prop} {A : Nat → Prop}
    (hdir : IsDirected F)
    (_hinf : ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ A n)
    (hdomA : ∀ g : Baire, ∃ f : Baire, F f ∧ DomOn A f g)
    (g : Baire) (p : HechlerCond F) :
    ∃ (q : HechlerCond F) (N : Nat),
      HechlerLe q p ∧
      ∀ (r : HechlerCond F) (m : Nat) (hm : m < r.stem.length),
        HechlerLe r q → N ≤ m → p.stem.length ≤ m → A m → g m < r.stem[m] := by
  rcases hdomA g with ⟨f₁, hf₁, N, hN⟩
  rcases hdir p.bound f₁ p.bound_mem hf₁ with ⟨h, hh, hph, hf₁h⟩
  refine ⟨⟨p.stem, h, hh⟩, N, ⟨stemPrefix_refl p.stem, hph, fun _ hn1 hn2 => by dsimp only at hn1; omega⟩, ?_⟩
  intro r m hm hrq hmN hpm hmA
  rcases hrq with ⟨_, _, hgt⟩
  have h1 : g m ≤ f₁ m := hN m hmN hmA
  have h2 : f₁ m ≤ h m := hf₁h m
  have h3 : h m < r.stem[m] := hgt m hm hpm
  omega

end DominatingRealsAndObstructions

section ConcreteWitnesses

private theorem diffFamily_directed (h : Baire) : IsDirected (diffTendstoInftyFamily h) := by
  intro f g hf hg
  refine ⟨ptMax f g, ?_, fun _ => Nat.le_max_left _ _, fun _ => Nat.le_max_right _ _⟩
  intro M'
  rcases hf M' with ⟨N1, hN1⟩
  rcases hg M' with ⟨N2, hN2⟩
  refine ⟨max N1 N2, fun n hn => ?_⟩
  dsimp only [ptMax]
  cases Nat.le_total (f n) (g n) with
  | inl hle =>
    rw [Nat.max_eq_right hle]
    exact hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  | inr hge =>
    rw [Nat.max_eq_left hge]
    exact hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)

private theorem diffFamily_downward (h : Baire) :
    DownwardClosed (diffTendstoInftyFamily h) := by
  intro f g hg hfg M
  rcases hg M with ⟨N, hN⟩
  exact ⟨N, fun n hn => Nat.le_trans (Nat.add_le_add_right (hfg n) M) (hN n hn)⟩

private theorem diffFamily_noMaximal : NoMaximal (diffTendstoInftyFamily id) := by
  intro f hf
  let g : Baire := fun n => if n = 0 then f 0 + 1 else f n
  refine ⟨g, ?_, ?_, 0, ?_⟩
  · intro M
    rcases hf M with ⟨N, hN⟩
    refine ⟨max N 1, fun n hn => ?_⟩
    have hn0 : n ≠ 0 := by have := Nat.le_trans (Nat.le_max_right N 1) hn; omega
    have hgn : g n = f n := if_neg hn0
    rw [hgn]
    exact hN n (Nat.le_trans (Nat.le_max_left N 1) hn)
  · intro n
    by_cases h0 : n = 0
    · subst h0; simp [g]
    · simp [g, h0]
  · simp [g]

private theorem diffFamily_bounded_id (f : Baire) (hf : diffTendstoInftyFamily id f) :
    DomOn (fun _ => True) id f := by
  rcases hf 0 with ⟨N, hN⟩
  exact ⟨N, fun n hn _ => hN n hn⟩

private theorem fullBaire_witness :
    IsDirected (fun _ => True) ∧
    ClosedUnderMax (fun _ => True) ∧
    (∀ g : Baire, ∃ f : Baire, (fun _ => True) f ∧ DomOn (fun _ => True) f g) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f g _ _
    exact ⟨ptMax f g, trivial, fun _ => Nat.le_max_left _ _, fun _ => Nat.le_max_right _ _⟩
  · intro _ _ _ _; trivial
  · intro g
    exact ⟨g, trivial, 0, fun _ _ _ => Nat.le_refl _⟩

end ConcreteWitnesses

end OMA.P_mo_57763

theorem OMA.solution : type_of% @OMA.S_mo_57763.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F hdir
    exact ⟨fun s f g hf hg => OMA.P_mo_57763.hechler_compat_same_stem hdir s f g hf hg,
           fun A hA => OMA.P_mo_57763.hechler_antichain_countable hdir A hA⟩
  · intro F hmax
    exact ⟨fun p q hqp => OMA.P_mo_57763.jechToHechler_mono hmax hqp,
           fun p q => OMA.P_mo_57763.jechToHechler_compat_iff hmax p q,
           fun r => OMA.P_mo_57763.jechToHechler_surj hmax r⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro F b hb p N
      exact OMA.P_mo_57763.bounded_no_generic_dominating b hb p N
    · intro F enum henum
      exact OMA.P_mo_57763.countable_has_dominating_bound F enum henum
    · intro P p0 le d D htrans hdense
      exact OMA.P_mo_57763.countable_dense_no_dominating P p0 le d D htrans hdense
  · intro F A hdir hinf hdomA g p
    exact OMA.P_mo_57763.dominating_on_subset hdir hinf hdomA g p
  · exact ⟨OMA.P_mo_57763.diffFamily_directed id,
           OMA.P_mo_57763.diffFamily_downward id,
           OMA.P_mo_57763.diffFamily_noMaximal,
           OMA.P_mo_57763.diffFamily_bounded_id⟩
  · exact OMA.P_mo_57763.fullBaire_witness
