/-!
# Pure-Init Lean 4.36.0 Formalization of Tamari Interval Valence Conjectures

Formalizes the unconditional, all-n proofs of:
  1. Non-crossing interval-pair model FG_n and exact support/active-set cardinalities.
  2. deg_y + deg_ybar <= n - 1 directly from compatibility.
  3. Disjointness of blocking witness sets W_i in supp(g) (and dually in supp(f)).
  4. deg_x + deg_y + deg_ybar >= n - 1 and deg_xbar + deg_y + deg_ybar >= n - 1.
  5. Chapoton (arXiv:1711.05027v1) Conjecture 4.6 (degree minimality characterization).
  6. Exact equality of the sets in Conjecture 4.7 and Proposition 4.8 (c3_iff_full).
  7. Forward and reverse directions of the bijection between C_n and non-crossing
     partial matchings on {0, ..., n-2} (Chapoton Conjecture 4.7).
  8. Antichain property of C_n in Int(Tam_n) (Chapoton's remark after Conj. 4.7).

Zero external imports (Pure Init), zero sorry, zero native_decide, zero custom axioms.
-/

namespace TamariValence

attribute [local instance] Classical.propDecidable

/-- Valid non-crossing right/left-interval pair representing an element of Int(Tam_n). -/
structure FG (n : Nat) where
  f : Nat → Nat
  g : Nat → Nat
  hn : 1 ≤ n
  r1_lo : ∀ i, i < n → i ≤ f i
  r1_hi : ∀ i, i < n → f i < n
  r2 : ∀ i b, i < n → i < b → b ≤ f i → f b ≤ f i
  l1_hi : ∀ j, j < n → g j ≤ j
  l2 : ∀ a j, j < n → g j ≤ a → a < j → g j ≤ g a
  compat : ∀ i j, i < n → j < n → i < j → f i < j ∨ i < g j

/-- Helper: range [0, n) as a list of natural numbers. -/
def rangeList (n : Nat) : List Nat := List.range n

theorem mem_rangeList {n k : Nat} : k ∈ rangeList n ↔ k < n := by
  simp [rangeList]

theorem nodup_rangeList (n : Nat) : (rangeList n).Nodup := by
  simp [rangeList, List.nodup_range]

/-- Helper: Nodup subset length bound. -/
theorem length_le_of_subset_nodup {α : Type} [BEq α] [LawfulBEq α] {xs ys : List α}
    (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a t ih =>
    have ⟨ha_not, hnd_t⟩ := List.nodup_cons.mp hnd
    have ha_in : a ∈ ys := hsub a (List.mem_cons_self ..)
    have hlen_erase : ys.length = (ys.erase a).length + 1 := by
      have hpos : 0 < ys.length := List.length_pos_of_mem ha_in
      rw [List.length_erase_of_mem ha_in]
      omega
    have hsub_t : ∀ x ∈ t, x ∈ ys.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => ha_not (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih hnd_t hsub_t
    show t.length + 1 ≤ ys.length
    omega

/-- Helper: injectivity on a Nodup list preserves Nodup under map. -/
theorem nodup_map_of_inj_on {α β : Type} {xs : List α} (h : α → β)
    (hnd : xs.Nodup)
    (hinj : ∀ x ∈ xs, ∀ y ∈ xs, h x = h y → x = y) :
    (xs.map h).Nodup := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    have ⟨ha_not, hnd_t⟩ := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨?_, ih hnd_t
      (fun x hx y hy hxy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy)⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hba⟩
    have hab : b = a := hinj b (List.mem_cons_of_mem a hb) a (List.mem_cons_self ..) hba
    exact ha_not (hab ▸ hb)

/-- Helper: injectivity on a Nodup list implies length <= codomain Nodup list length. -/
theorem length_le_of_inj_on {α β : Type} [BEq β] [LawfulBEq β] {xs : List α} {ys : List β}
    (h : α → β) (hnd : xs.Nodup)
    (hmaps : ∀ x ∈ xs, h x ∈ ys)
    (hinj : ∀ x ∈ xs, ∀ y ∈ xs, h x = h y → x = y) :
    xs.length ≤ ys.length := by
  have hnd_map := nodup_map_of_inj_on h hnd hinj
  have hsub : ∀ z ∈ xs.map h, z ∈ ys := by
    intro z hz
    rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
    exact hmaps x hx
  have hlen := length_le_of_subset_nodup hnd_map hsub
  simpa using hlen

/-- Helper: sum of a function on a list. -/
def listSum (xs : List Nat) (w : Nat → Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: rest => w x + listSum rest w

theorem listSum_le_of_le {xs : List Nat} {w1 w2 : Nat → Nat}
    (h : ∀ x ∈ xs, w1 x ≤ w2 x) : listSum xs w1 ≤ listSum xs w2 := by
  induction xs with
  | nil => simp [listSum]
  | cons a t ih =>
    simp [listSum]
    exact Nat.add_le_add (h a (List.mem_cons_self ..)) (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

theorem listSum_eq_imp_eq {xs : List Nat} {w1 w2 : Nat → Nat}
    (hle : ∀ x ∈ xs, w1 x ≤ w2 x)
    (hsum : listSum xs w1 = listSum xs w2) :
    ∀ x ∈ xs, w1 x = w2 x := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons a t ih =>
    have ha := hle a (List.mem_cons_self ..)
    have ht := listSum_le_of_le (fun x hx => hle x (List.mem_cons_of_mem a hx))
    simp [listSum] at hsum
    have ha_eq : w1 a = w2 a := by omega
    have ht_eq : listSum t w1 = listSum t w2 := by omega
    intro x hx
    cases hx with
    | head => exact ha_eq
    | tail _ hxt => exact ih (fun y hy => hle y (List.mem_cons_of_mem a hy)) ht_eq x hxt

theorem listSum_perm {xs ys : List Nat} (hp : xs.Perm ys) (w : Nat → Nat) :
    listSum xs w = listSum ys w := by
  induction hp with
  | nil => rfl
  | cons a _ ih => simp [listSum, ih]
  | swap a b t => simp [listSum]; omega
  | trans _ _ ih1 ih2 => exact Eq.trans ih1 ih2

theorem count_eq_one_of_nodup_mem {xs : List Nat} (hnd : xs.Nodup) {y : Nat} (hy : y ∈ xs) :
    xs.count y = 1 := by
  induction xs with
  | nil => cases hy
  | cons a t ih =>
    have ⟨ha, ht⟩ := List.nodup_cons.mp hnd
    cases hy with
    | head =>
      have hc0 : t.count y = 0 := List.count_eq_zero.mpr ha
      simp [hc0]
    | tail _ hyt =>
      have hne : a ≠ y := fun he => ha (he ▸ hyt)
      have hct := ih ht hyt
      have hbeq : (a == y) = false := by simp [hne]
      rw [List.count_cons, hbeq]
      simpa using hct

theorem listSum_map_bij {xs ys : List Nat} (φ : Nat → Nat) (w : Nat → Nat)
    (hnd_x : xs.Nodup) (hnd_y : ys.Nodup)
    (hmaps : ∀ x ∈ xs, φ x ∈ ys)
    (hinj : ∀ x ∈ xs, ∀ y ∈ xs, φ x = φ y → x = y)
    (hsurj : ∀ y ∈ ys, ∃ x ∈ xs, φ x = y) :
    listSum xs (fun x => w (φ x)) = listSum ys w := by
  have hnd_map := nodup_map_of_inj_on φ hnd_x hinj
  have hiff : ∀ y, y ∈ xs.map φ ↔ y ∈ ys := by
    intro y
    constructor
    · intro hy
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact hmaps x hx
    · intro hy
      rcases hsurj y hy with ⟨x, hx, rfl⟩
      exact List.mem_map_of_mem hx
  have hperm : (xs.map φ).Perm ys :=
    List.perm_iff_count.mpr (fun y => by
      by_cases hy : y ∈ ys
      · rw [count_eq_one_of_nodup_mem hnd_map ((hiff y).mpr hy),
            count_eq_one_of_nodup_mem hnd_y hy]
      · rw [List.count_eq_zero.mpr (fun h => hy ((hiff y).mp h)),
            List.count_eq_zero.mpr hy])
  have hls : ∀ zs : List Nat, listSum zs (fun x => w (φ x)) = listSum (zs.map φ) w := by
    intro zs
    induction zs with
    | nil => rfl
    | cons a t ih => simp [listSum, ih]
  exact Eq.trans (hls xs) (listSum_perm hperm w)

/-! ## Support, Active, Passing, and Blocking Predicates -/

def isSuppF {n : Nat} (fg : FG n) (i : Nat) : Bool :=
  decide (i < n ∧ i < fg.f i)

def isSuppG {n : Nat} (fg : FG n) (j : Nat) : Bool :=
  decide (j < n ∧ fg.g j < j)

def isActF {n : Nat} (fg : FG n) (i : Nat) : Bool :=
  decide (i < n ∧ fg.f i + 1 < n ∧ ∀ a, a < i → fg.f a ≠ fg.f i)

noncomputable def isActG {n : Nat} (fg : FG n) (j : Nat) : Bool :=
  decide (j < n ∧ 0 < fg.g j ∧ ∀ b, j < b → b < n → fg.g b ≠ fg.g j)

noncomputable def isBadF {n : Nat} (fg : FG n) (i : Nat) : Bool :=
  decide (isActF fg i = true ∧ ∃ k, fg.f i + 1 ≤ k ∧ k ≤ fg.f (fg.f i + 1) ∧ fg.g k ≤ i)

noncomputable def isBadG {n : Nat} (fg : FG n) (j : Nat) : Bool :=
  decide (isActG fg j = true ∧ ∃ k, fg.g (fg.g j - 1) ≤ k ∧ k ≤ fg.g j - 1 ∧ j ≤ fg.f k)

noncomputable def isPassF {n : Nat} (fg : FG n) (i : Nat) : Bool :=
  decide (isActF fg i = true ∧ ¬(∃ k, fg.f i + 1 ≤ k ∧ k ≤ fg.f (fg.f i + 1) ∧ fg.g k ≤ i))

noncomputable def isPassG {n : Nat} (fg : FG n) (j : Nat) : Bool :=
  decide (isActG fg j = true ∧ ¬(∃ k, fg.g (fg.g j - 1) ≤ k ∧ k ≤ fg.g j - 1 ∧ j ≤ fg.f k))

def suppF {n : Nat} (fg : FG n) : List Nat := (rangeList n).filter (isSuppF fg)
def suppG {n : Nat} (fg : FG n) : List Nat := (rangeList n).filter (isSuppG fg)
def actF  {n : Nat} (fg : FG n) : List Nat := (rangeList n).filter (isActF fg)
noncomputable def actG  {n : Nat} (fg : FG n) : List Nat := (rangeList n).filter (isActG fg)
noncomputable def badF  {n : Nat} (fg : FG n) : List Nat := (rangeList n).filter (isBadF fg)
noncomputable def badG  {n : Nat} (fg : FG n) : List Nat := (rangeList n).filter (isBadG fg)
noncomputable def passF {n : Nat} (fg : FG n) : List Nat := (rangeList n).filter (isPassF fg)
noncomputable def passG {n : Nat} (fg : FG n) : List Nat := (rangeList n).filter (isPassG fg)

noncomputable def degX  {n : Nat} (fg : FG n) : Nat := (passF fg).length
def degY  {n : Nat} (fg : FG n) : Nat := (suppG fg).length
def degYb {n : Nat} (fg : FG n) : Nat := (suppF fg).length
noncomputable def degXb {n : Nat} (fg : FG n) : Nat := (passG fg).length

theorem filter_partition_length (xs : List Nat) (p q : Nat → Bool)
    (h : ∀ x ∈ xs, (p x = true ∨ q x = true) ∧ ¬(p x = true ∧ q x = true)) :
    (xs.filter p).length + (xs.filter q).length = xs.length := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    have ⟨hor, hnand⟩ := h a (List.mem_cons_self ..)
    have hrec := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    cases hp : p a <;> cases hq : q a
    · rcases hor with h1 | h2 <;> simp_all
    · simp [List.filter, hp, hq]; omega
    · simp [List.filter, hp, hq]; omega
    · exact absurd ⟨hp, hq⟩ hnand

theorem mem_suppF {n i : Nat} {fg : FG n} : i ∈ suppF fg ↔ i < n ∧ i < fg.f i := by
  simp [suppF, isSuppF, mem_rangeList]

theorem mem_suppG {n j : Nat} {fg : FG n} : j ∈ suppG fg ↔ j < n ∧ fg.g j < j := by
  simp [suppG, isSuppG, mem_rangeList]

theorem mem_actF {n i : Nat} {fg : FG n} :
    i ∈ actF fg ↔ i < n ∧ fg.f i + 1 < n ∧ ∀ a, a < i → fg.f a ≠ fg.f i := by
  simp [actF, isActF, mem_rangeList]

theorem mem_actG {n j : Nat} {fg : FG n} :
    j ∈ actG fg ↔ j < n ∧ 0 < fg.g j ∧ ∀ b, j < b → b < n → fg.g b ≠ fg.g j := by
  simp [actG, isActG, mem_rangeList]

theorem mem_badF {n i : Nat} {fg : FG n} :
    i ∈ badF fg ↔ i ∈ actF fg ∧ ∃ k, fg.f i + 1 ≤ k ∧ k ≤ fg.f (fg.f i + 1) ∧ fg.g k ≤ i := by
  constructor
  · intro h
    simp only [badF, List.mem_filter, isBadF, decide_eq_true_eq, mem_rangeList] at h
    exact ⟨by simpa [actF, mem_rangeList] using And.intro h.1 h.2.1, h.2.2⟩
  · intro ⟨hact, hex⟩
    have ⟨hin, _, _⟩ := mem_actF.mp hact
    simp only [badF, List.mem_filter, isBadF, decide_eq_true_eq, mem_rangeList]
    exact ⟨hin, (List.mem_filter.mp hact).2, hex⟩

theorem mem_passF {n i : Nat} {fg : FG n} :
    i ∈ passF fg ↔ i ∈ actF fg ∧ ¬(∃ k, fg.f i + 1 ≤ k ∧ k ≤ fg.f (fg.f i + 1) ∧ fg.g k ≤ i) := by
  constructor
  · intro h
    simp only [passF, List.mem_filter, isPassF, decide_eq_true_eq, mem_rangeList] at h
    exact ⟨by simpa [actF, mem_rangeList] using And.intro h.1 h.2.1, h.2.2⟩
  · intro ⟨hact, hex⟩
    have ⟨hin, _, _⟩ := mem_actF.mp hact
    simp only [passF, List.mem_filter, isPassF, decide_eq_true_eq, mem_rangeList]
    exact ⟨hin, (List.mem_filter.mp hact).2, hex⟩

theorem mem_badG {n j : Nat} {fg : FG n} :
    j ∈ badG fg ↔ j ∈ actG fg ∧ ∃ k, fg.g (fg.g j - 1) ≤ k ∧ k ≤ fg.g j - 1 ∧ j ≤ fg.f k := by
  constructor
  · intro h
    simp only [badG, List.mem_filter, isBadG, decide_eq_true_eq, mem_rangeList] at h
    exact ⟨by simpa [actG, mem_rangeList] using And.intro h.1 h.2.1, h.2.2⟩
  · intro ⟨hact, hex⟩
    have ⟨hjn, _, _⟩ := mem_actG.mp hact
    simp only [badG, List.mem_filter, isBadG, decide_eq_true_eq, mem_rangeList]
    exact ⟨hjn, (List.mem_filter.mp hact).2, hex⟩

theorem mem_passG {n j : Nat} {fg : FG n} :
    j ∈ passG fg ↔ j ∈ actG fg ∧ ¬(∃ k, fg.g (fg.g j - 1) ≤ k ∧ k ≤ fg.g j - 1 ∧ j ≤ fg.f k) := by
  constructor
  · intro h
    simp only [passG, List.mem_filter, isPassG, decide_eq_true_eq, mem_rangeList] at h
    exact ⟨by simpa [actG, mem_rangeList] using And.intro h.1 h.2.1, h.2.2⟩
  · intro ⟨hact, hex⟩
    have ⟨hjn, _, _⟩ := mem_actG.mp hact
    simp only [passG, List.mem_filter, isPassG, decide_eq_true_eq, mem_rangeList]
    exact ⟨hjn, (List.mem_filter.mp hact).2, hex⟩

theorem nodup_filter_range (n : Nat) (p : Nat → Bool) : ((rangeList n).filter p).Nodup :=
  (nodup_rangeList n).filter p

theorem actF_split {n : Nat} (fg : FG n) : degX fg + (badF fg).length = (actF fg).length := by
  have hpe : passF fg = (actF fg).filter (fun i =>
      decide (¬(∃ k, fg.f i + 1 ≤ k ∧ k ≤ fg.f (fg.f i + 1) ∧ fg.g k ≤ i))) := by
    rw [passF, actF, List.filter_filter]
    apply List.filter_congr
    intro i _
    apply Bool.eq_iff_iff.mpr
    simp only [isPassF, Bool.and_eq_true, decide_eq_true_eq]
    exact And.comm
  have hbe : badF fg = (actF fg).filter (fun i =>
      decide (∃ k, fg.f i + 1 ≤ k ∧ k ≤ fg.f (fg.f i + 1) ∧ fg.g k ≤ i)) := by
    rw [badF, actF, List.filter_filter]
    apply List.filter_congr
    intro i _
    apply Bool.eq_iff_iff.mpr
    simp only [isBadF, Bool.and_eq_true, decide_eq_true_eq]
    exact And.comm
  show (passF fg).length + (badF fg).length = (actF fg).length
  rw [hpe, hbe]
  apply filter_partition_length
  intro i _
  by_cases hex : ∃ k, fg.f i + 1 ≤ k ∧ k ≤ fg.f (fg.f i + 1) ∧ fg.g k ≤ i
  · simp [hex]
  · simp [hex]

theorem actG_split {n : Nat} (fg : FG n) : degXb fg + (badG fg).length = (actG fg).length := by
  have hpe : passG fg = (actG fg).filter (fun j =>
      decide (¬(∃ k, fg.g (fg.g j - 1) ≤ k ∧ k ≤ fg.g j - 1 ∧ j ≤ fg.f k))) := by
    rw [passG, actG, List.filter_filter]
    apply List.filter_congr
    intro j _
    apply Bool.eq_iff_iff.mpr
    simp only [isPassG, Bool.and_eq_true, decide_eq_true_eq]
    exact And.comm
  have hbe : badG fg = (actG fg).filter (fun j =>
      decide (∃ k, fg.g (fg.g j - 1) ≤ k ∧ k ≤ fg.g j - 1 ∧ j ≤ fg.f k)) := by
    rw [badG, actG, List.filter_filter]
    apply List.filter_congr
    intro j _
    apply Bool.eq_iff_iff.mpr
    simp only [isBadG, Bool.and_eq_true, decide_eq_true_eq]
    exact And.comm
  show (passG fg).length + (badG fg).length = (actG fg).length
  rw [hpe, hbe]
  apply filter_partition_length
  intro j _
  by_cases hex : ∃ k, fg.g (fg.g j - 1) ≤ k ∧ k ≤ fg.g j - 1 ∧ j ≤ fg.f k
  · simp [hex]
  · simp [hex]

/-! ## Non-Crossing Fixed-Point & Exact Cardinality Lemmas -/

theorem not_in_im_f_of_supp {n v : Nat} (fg : FG n) (hv : v ∈ suppF fg) :
    ∀ a, a < n → fg.f a ≠ v := by
  have ⟨hvn, hfv⟩ := mem_suppF.mp hv
  intro a han hfa
  have hal : a ≤ v := by have := fg.r1_lo a han; omega
  by_cases heq : a = v
  · subst heq; omega
  · have hle : fg.f v ≤ fg.f a := fg.r2 a v han (by omega) (by omega)
    omega

theorem not_in_im_g_of_supp {n v : Nat} (fg : FG n) (hv : v ∈ suppG fg) :
    ∀ b, b < n → fg.g b ≠ v := by
  have ⟨hvn, hgv⟩ := mem_suppG.mp hv
  intro b hbn hgb
  have hbl : v ≤ b := by have := fg.l1_hi b hbn; omega
  by_cases heq : b = v
  · subst heq; omega
  · have hle : fg.g b ≤ fg.g v := fg.l2 v b hbn (by omega) (by omega)
    omega

def firstPreF {n : Nat} (fg : FG n) (v : Nat) : Nat :=
  match (rangeList n).filter (fun a => decide (fg.f a = v)) with
  | a :: _ => a
  | [] => v

theorem firstPreF_spec {n v : Nat} (fg : FG n) (hv : v < n) (hfv : fg.f v = v) :
    firstPreF fg v < n ∧ fg.f (firstPreF fg v) = v ∧ ∀ a, a < firstPreF fg v → fg.f a ≠ v := by
  have hmem_v : v ∈ (rangeList n).filter (fun a => decide (fg.f a = v)) := by
    simp [mem_rangeList, hv, hfv]
  have hhead : ∃ a rest, (rangeList n).filter (fun a => decide (fg.f a = v)) = a :: rest := by
    cases h : (rangeList n).filter (fun a => decide (fg.f a = v)) with
    | nil => simp [h] at hmem_v
    | cons a rest => exact ⟨a, rest, rfl⟩
  rcases hhead with ⟨a, rest, heq⟩
  have hfp : firstPreF fg v = a := by simp [firstPreF, heq]
  have ha_mem : a ∈ (rangeList n).filter (fun a => decide (fg.f a = v)) := by simp [heq]
  have ⟨han, hfa⟩ : a < n ∧ fg.f a = v := by simpa [mem_rangeList] using ha_mem
  have hmin : ∀ x, x < a → fg.f x ≠ v := by
    intro x hxa hfx
    have hx_mem : x ∈ (rangeList n).filter (fun a => decide (fg.f a = v)) := by
      simp [mem_rangeList, Nat.lt_trans hxa han, hfx]
    have hsorted : ((rangeList n).filter (fun a => decide (fg.f a = v))).Pairwise (· < ·) := by
      have hr : (rangeList n).Pairwise (· < ·) := by
        simpa [rangeList] using List.pairwise_lt_range (n := n)
      exact hr.filter _
    rw [heq] at hsorted hx_mem
    have hlt_all := (List.pairwise_cons.mp hsorted).1
    cases hx_mem with
    | head => omega
    | tail _ hrest => have := hlt_all x hrest; omega
  rw [hfp]
  exact ⟨han, hfa, hmin⟩

def lastPreG {n : Nat} (fg : FG n) (v : Nat) : Nat :=
  match ((rangeList n).filter (fun b => decide (fg.g b = v))).reverse with
  | b :: _ => b
  | [] => v

theorem lastPreG_spec {n v : Nat} (fg : FG n) (hv : v < n) (hgv : fg.g v = v) :
    lastPreG fg v < n ∧ fg.g (lastPreG fg v) = v ∧ ∀ b, lastPreG fg v < b → b < n → fg.g b ≠ v := by
  have hmem_v : v ∈ ((rangeList n).filter (fun b => decide (fg.g b = v))).reverse := by
    simp [mem_rangeList, hv, hgv]
  have hhead : ∃ b rest, ((rangeList n).filter (fun b => decide (fg.g b = v))).reverse = b :: rest := by
    cases h : ((rangeList n).filter (fun b => decide (fg.g b = v))).reverse with
    | nil => simp [h] at hmem_v
    | cons b rest => exact ⟨b, rest, rfl⟩
  rcases hhead with ⟨b, rest, heq⟩
  have hlp : lastPreG fg v = b := by simp [lastPreG, heq]
  have hb_mem : b ∈ (rangeList n).filter (fun b => decide (fg.g b = v)) := by
    exact List.mem_reverse.mp (by simp [heq])
  have ⟨hbn, hgb⟩ : b < n ∧ fg.g b = v := by simpa [mem_rangeList] using hb_mem
  have hmax : ∀ y, b < y → y < n → fg.g y ≠ v := by
    intro y hby hyn hgy
    have hy_mem : y ∈ ((rangeList n).filter (fun b => decide (fg.g b = v))).reverse := by
      simp [mem_rangeList, hyn, hgy]
    have hsorted : ((rangeList n).filter (fun b => decide (fg.g b = v))).Pairwise (· < ·) := by
      have hr : (rangeList n).Pairwise (· < ·) := by
        simpa [rangeList] using List.pairwise_lt_range (n := n)
      exact hr.filter _
    have hrev_sorted : (((rangeList n).filter (fun b => decide (fg.g b = v))).reverse).Pairwise (· > ·) :=
      List.pairwise_reverse.mpr hsorted
    rw [heq] at hrev_sorted hy_mem
    have hgt_all := (List.pairwise_cons.mp hrev_sorted).1
    cases hy_mem with
    | head => omega
    | tail _ hrest => have := hgt_all y hrest; omega
  rw [hlp]
  exact ⟨hbn, hgb, hmax⟩

theorem range_eq_cons_range' {n : Nat} (hn : 1 ≤ n) :
    rangeList n = 0 :: List.range' 1 (n - 1) := by
  cases n with
  | zero => omega
  | succ m =>
    simp [rangeList, List.range_succ_eq_map, List.range'_eq_map_range]
    intro a _
    omega

theorem actF_add_suppF {n : Nat} (fg : FG n) : (actF fg).length + (suppF fg).length = n - 1 := by
  let fixedF := (rangeList (n - 1)).filter (fun v => decide (fg.f v = v))
  have hpart : fixedF.length + (suppF fg).length = n - 1 := by
    have hse : suppF fg = (rangeList (n - 1)).filter (fun v => decide (fg.f v ≠ v)) := by
      have hr_eq : rangeList n = rangeList (n - 1) ++ [n - 1] := by
        cases h : n with
        | zero => have := fg.hn; omega
        | succ m => simp [rangeList, List.range_succ]
      rw [suppF, hr_eq, List.filter_append]
      have hlast : isSuppF fg (n - 1) = false := by
        have hle := fg.r1_hi (n - 1) (by have := fg.hn; omega)
        simp [isSuppF]; omega
      simp [hlast]
      apply List.filter_congr
      intro v hv
      have hvn : v < n := by have := mem_rangeList.mp hv; have := fg.hn; omega
      have hlo := fg.r1_lo v hvn
      apply Bool.eq_iff_iff.mpr
      simp only [isSuppF, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
      constructor
      · intro ⟨_, hlt⟩; omega
      · intro hne; exact ⟨hvn, by omega⟩
    rw [hse]
    have h := filter_partition_length (rangeList (n - 1))
      (fun v => decide (fg.f v = v))
      (fun v => decide (fg.f v ≠ v))
      (fun v _ => by by_cases he : fg.f v = v <;> simp [he])
    change ((rangeList (n - 1)).filter (fun v => decide (fg.f v = v))).length +
      ((rangeList (n - 1)).filter (fun v => decide (fg.f v ≠ v))).length = n - 1
    simpa [rangeList] using h
  have hact_eq : (actF fg).length = fixedF.length := by
    apply Nat.le_antisymm
    · apply length_le_of_inj_on fg.f (nodup_filter_range n (isActF fg))
      · intro i hi
        have ⟨hin, hfi1, _⟩ := mem_actF.mp hi
        simp [fixedF, mem_rangeList]
        refine ⟨by omega, ?_⟩
        by_cases he : fg.f (fg.f i) = fg.f i
        · exact he
        · have hgt : fg.f i < fg.f (fg.f i) := by have := fg.r1_lo (fg.f i) (by omega); omega
          exact absurd rfl (not_in_im_f_of_supp fg (mem_suppF.mpr ⟨by omega, hgt⟩) i hin)
      · intro i hi j hj hij
        have ⟨_, _, hmin_i⟩ := mem_actF.mp hi
        have ⟨_, _, hmin_j⟩ := mem_actF.mp hj
        by_cases hlt : i < j
        · exact absurd hij (hmin_j i hlt)
        · by_cases hgt : j < i
          · exact absurd hij.symm (hmin_i j hgt)
          · omega
    · apply length_le_of_inj_on (firstPreF fg) (nodup_filter_range (n - 1) _)
      · intro v hv
        have ⟨hvn1, hfv⟩ : v < n - 1 ∧ fg.f v = v := by simpa [fixedF, mem_rangeList] using hv
        have ⟨hpn, hfp, hmin⟩ := firstPreF_spec fg (by have := fg.hn; omega) hfv
        exact mem_actF.mpr ⟨hpn, by omega, fun a ha => by rw [hfp]; exact hmin a ha⟩
      · intro v1 hv1 v2 hv2 heq
        have ⟨h1n1, hfv1⟩ : v1 < n - 1 ∧ fg.f v1 = v1 := by simpa [fixedF, mem_rangeList] using hv1
        have ⟨h2n1, hfv2⟩ : v2 < n - 1 ∧ fg.f v2 = v2 := by simpa [fixedF, mem_rangeList] using hv2
        have h1 := (firstPreF_spec fg (by have := fg.hn; omega) hfv1).2.1
        have h2 := (firstPreF_spec fg (by have := fg.hn; omega) hfv2).2.1
        rw [← h1, heq, h2]
  omega

theorem suppG_eq_range' {n : Nat} (fg : FG n) :
    suppG fg = (List.range' 1 (n - 1)).filter (fun v => decide (fg.g v ≠ v)) := by
  rw [suppG, range_eq_cons_range' fg.hn, List.filter_cons]
  have h0 : isSuppG fg 0 = false := by simp [isSuppG]
  simp [h0]
  apply List.filter_congr
  intro v hv
  have hmem : 1 ≤ v ∧ v < n := by
    have := List.mem_range'.mp hv; have := fg.hn; omega
  have hhi := fg.l1_hi v hmem.2
  apply Bool.eq_iff_iff.mpr
  simp only [isSuppG, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · intro ⟨_, hlt⟩; omega
  · intro hne; exact ⟨hmem.2, by omega⟩

theorem actG_add_suppG {n : Nat} (fg : FG n) : (actG fg).length + (suppG fg).length = n - 1 := by
  let fixedG := (List.range' 1 (n - 1)).filter (fun v => decide (fg.g v = v))
  have hnd_r : (List.range' 1 (n - 1)).Nodup := List.nodup_range' ..
  have hpart : fixedG.length + (suppG fg).length = n - 1 := by
    rw [suppG_eq_range' fg]
    have h := filter_partition_length (List.range' 1 (n - 1))
      (fun v => decide (fg.g v = v))
      (fun v => decide (fg.g v ≠ v))
      (fun v _ => by by_cases he : fg.g v = v <;> simp [he])
    simpa [List.length_range'] using h
  have hact_eq : (actG fg).length = fixedG.length := by
    apply Nat.le_antisymm
    · apply length_le_of_inj_on fg.g (nodup_filter_range n (isActG fg))
      · intro j hj
        have ⟨hjn, hgj_pos, _⟩ := mem_actG.mp hj
        change fg.g j ∈ (List.range' 1 (n - 1)).filter (fun v => decide (fg.g v = v))
        rw [List.mem_filter, List.mem_range'_1]
        refine ⟨⟨by omega, by have := fg.l1_hi j hjn; omega⟩, decide_eq_true ?_⟩
        by_cases he : fg.g (fg.g j) = fg.g j
        · exact he
        · have hlt : fg.g (fg.g j) < fg.g j := by
            have := fg.l1_hi (fg.g j) (by have := fg.l1_hi j hjn; omega); omega
          exact absurd rfl (not_in_im_g_of_supp fg
            (mem_suppG.mpr ⟨by have := fg.l1_hi j hjn; omega, hlt⟩) j hjn)
      · intro j1 hj1 j2 hj2 heq
        have ⟨h1n, _, hmax1⟩ := mem_actG.mp hj1
        have ⟨h2n, _, hmax2⟩ := mem_actG.mp hj2
        by_cases hlt : j1 < j2
        · exact absurd heq.symm (hmax1 j2 hlt h2n)
        · by_cases hgt : j2 < j1
          · exact absurd heq (hmax2 j1 hgt h1n)
          · omega
    · apply length_le_of_inj_on (lastPreG fg) (hnd_r.filter _)
      · intro v hv
        have ⟨hvr, hgv⟩ : (v ∈ List.range' 1 (n - 1)) ∧ fg.g v = v := by
          simpa [fixedG] using hv
        have hvr' : 1 ≤ v ∧ v < 1 + (n - 1) := List.mem_range'_1.mp hvr
        have ⟨hpn, hgp, hmax⟩ := lastPreG_spec fg (by have := fg.hn; omega) hgv
        exact mem_actG.mpr ⟨hpn, by omega, fun b hpb hbn => by rw [hgp]; exact hmax b hpb hbn⟩
      · intro v1 hv1 v2 hv2 heq
        have ⟨hvr1, hgv1⟩ : (v1 ∈ List.range' 1 (n - 1)) ∧ fg.g v1 = v1 := by
          simpa [fixedG] using hv1
        have ⟨hvr2, hgv2⟩ : (v2 ∈ List.range' 1 (n - 1)) ∧ fg.g v2 = v2 := by
          simpa [fixedG] using hv2
        have h1' : 1 ≤ v1 ∧ v1 < 1 + (n - 1) := List.mem_range'_1.mp hvr1
        have h2' : 1 ≤ v2 ∧ v2 < 1 + (n - 1) := List.mem_range'_1.mp hvr2
        have h1 := (lastPreG_spec fg (by have := fg.hn; omega) hgv1).2.1
        have h2 := (lastPreG_spec fg (by have := fg.hn; omega) hgv2).2.1
        rw [← h1, heq, h2]
  omega

theorem degX_add_degYb_le {n : Nat} (fg : FG n) : degX fg + degYb fg ≤ n - 1 := by
  have h1 := actF_split fg; have h2 := actF_add_suppF fg
  change (passF fg).length + (badF fg).length = (actF fg).length at h1
  show (passF fg).length + (suppF fg).length ≤ n - 1; omega

theorem degXb_add_degY_le {n : Nat} (fg : FG n) : degXb fg + degY fg ≤ n - 1 := by
  have h1 := actG_split fg; have h2 := actG_add_suppG fg
  change (passG fg).length + (badG fg).length = (actG fg).length at h1
  show (passG fg).length + (suppG fg).length ≤ n - 1; omega

/-! ## Theorem: deg_y + deg_ybar <= n - 1 (Direct from Compatibility) -/

theorem degY_add_degYb_le {n : Nat} (fg : FG n) : degY fg + degYb fg ≤ n - 1 := by
  have hsuppF_not_g : ∀ i ∈ suppF fg,
      i + 1 ∈ (List.range' 1 (n - 1)).filter (fun j => decide (fg.g j = j)) := by
    intro i hi
    have ⟨hin, hfi⟩ := mem_suppF.mp hi
    have hi1n : i + 1 < n := by have := fg.r1_hi i hin; omega
    have hcomp := fg.compat i (i + 1) hin hi1n (by omega)
    have hgi : fg.g (i + 1) = i + 1 := by have := fg.l1_hi (i + 1) hi1n; omega
    rw [List.mem_filter, List.mem_range'_1]
    exact ⟨⟨by omega, by have := fg.r1_hi i hin; omega⟩, decide_eq_true hgi⟩
  have hle_fixed : (suppF fg).length ≤
      ((List.range' 1 (n - 1)).filter (fun j => decide (fg.g j = j))).length :=
    length_le_of_inj_on (· + 1) (nodup_filter_range n (isSuppF fg)) hsuppF_not_g (fun _ _ _ _ h => by omega)
  have hpart : ((List.range' 1 (n - 1)).filter (fun j => decide (fg.g j = j))).length +
      (suppG fg).length = n - 1 := by
    rw [suppG_eq_range' fg]
    have h := filter_partition_length (List.range' 1 (n - 1))
      (fun v => decide (fg.g v = v))
      (fun v => decide (fg.g v ≠ v))
      (fun v _ => by by_cases he : fg.g v = v <;> simp [he])
    simpa [List.length_range'] using h
  show (suppG fg).length + (suppF fg).length ≤ n - 1; omega

/-! ## Theorem 2: Blocking-Witness Disjointness & Chapoton Conjecture 4.6 -/

theorem bad_witness_disjoint_f {n i1 i2 k : Nat} (fg : FG n)
    (hi1 : i1 ∈ actF fg) (hi2 : i2 ∈ actF fg) (hlt : i1 < i2)
    (hk1_lo : fg.f i1 + 1 ≤ k) (hk1_hi : k ≤ fg.f (fg.f i1 + 1)) (hgk1 : fg.g k ≤ i1)
    (hk2_lo : fg.f i2 + 1 ≤ k) (hk2_hi : k ≤ fg.f (fg.f i2 + 1)) : False := by
  have ⟨hi1n, hp1n, _⟩ := mem_actF.mp hi1
  have ⟨hi2n, _, hmin2⟩ := mem_actF.mp hi2
  have hne : fg.f i1 ≠ fg.f i2 := hmin2 i1 hlt
  have hkn : k < n := by have := fg.r1_hi (fg.f i1 + 1) hp1n; omega
  by_cases hcase : i2 ≤ fg.f i1
  · have hf2_le : fg.f i2 ≤ fg.f i1 := fg.r2 i1 i2 hi1n hlt hcase
    have hp2_le : fg.f i2 + 1 ≤ fg.f i1 := by omega
    have hi2_le_f2 : i2 ≤ fg.f i2 := fg.r1_lo i2 hi2n
    have hfp2_le : fg.f (fg.f i2 + 1) ≤ fg.f i1 := fg.r2 i1 (fg.f i2 + 1) hi1n (by omega) hp2_le
    omega
  · have hi2_le_f2 : i2 ≤ fg.f i2 := fg.r1_lo i2 hi2n
    have hi1_le_f1 : i1 ≤ fg.f i1 := fg.r1_lo i1 hi1n
    have hcomp := fg.compat (fg.f i1 + 1) k hp1n hkn (by omega)
    omega

theorem bad_witness_disjoint_g {n j1 j2 k : Nat} (fg : FG n)
    (hj1 : j1 ∈ actG fg) (hj2 : j2 ∈ actG fg) (hlt : j1 < j2)
    (hk1_lo : fg.g (fg.g j1 - 1) ≤ k) (hk1_hi : k ≤ fg.g j1 - 1)
    (hk2_lo : fg.g (fg.g j2 - 1) ≤ k) (hk2_hi : k ≤ fg.g j2 - 1) (hfk2 : j2 ≤ fg.f k) : False := by
  have ⟨hj1n, hgj1_pos, hmax1⟩ := mem_actG.mp hj1
  have ⟨hj2n, _, _⟩ := mem_actG.mp hj2
  have hne : fg.g j2 ≠ fg.g j1 := hmax1 j2 hlt hj2n
  have hq2n : fg.g j2 - 1 < n := by have := fg.l1_hi j2 hj2n; omega
  have hkn : k < n := by omega
  by_cases hcase : fg.g j2 ≤ j1
  · have hg1_ge : fg.g j2 ≤ fg.g j1 := fg.l2 j1 j2 hj2n hcase hlt
    have hgj2_le : fg.g j2 ≤ fg.g j1 - 1 := by omega
    have hgj1_le : fg.g j1 ≤ j1 := fg.l1_hi j1 hj1n
    have hgq1_ge : fg.g j2 ≤ fg.g (fg.g j1 - 1) := fg.l2 (fg.g j1 - 1) j2 hj2n hgj2_le (by omega)
    omega
  · have hgj1_le : fg.g j1 ≤ j1 := fg.l1_hi j1 hj1n
    have hgj2_le : fg.g j2 ≤ j2 := fg.l1_hi j2 hj2n
    have hcomp := fg.compat k (fg.g j2 - 1) hkn hq2n (by omega)
    omega

noncomputable def witnessF {n : Nat} (fg : FG n) (i : Nat) : Nat :=
  if h : ∃ k, fg.f i + 1 ≤ k ∧ k ≤ fg.f (fg.f i + 1) ∧ fg.g k ≤ i then Classical.choose h else 0

noncomputable def witnessG {n : Nat} (fg : FG n) (j : Nat) : Nat :=
  if h : ∃ k, fg.g (fg.g j - 1) ≤ k ∧ k ≤ fg.g j - 1 ∧ j ≤ fg.f k then Classical.choose h else 0

theorem badF_length_le_suppG {n : Nat} (fg : FG n) : (badF fg).length ≤ (suppG fg).length := by
  apply length_le_of_inj_on (witnessF fg) (nodup_filter_range n (isBadF fg))
  · intro i hi
    have ⟨hact, hex⟩ := mem_badF.mp hi
    have ⟨hin, hp1n, _⟩ := mem_actF.mp hact
    have hw : witnessF fg i = Classical.choose hex := by simp [witnessF, hex]
    have ⟨hk_lo, hk_hi, hgk⟩ := Classical.choose_spec hex
    rw [hw]
    have hi_le : i ≤ fg.f i := fg.r1_lo i hin
    have hkn : Classical.choose hex < n := by have := fg.r1_hi (fg.f i + 1) hp1n; omega
    exact mem_suppG.mpr ⟨hkn, by omega⟩
  · intro i1 hi1 i2 hi2 heq
    have ⟨hact1, hex1⟩ := mem_badF.mp hi1
    have ⟨hact2, hex2⟩ := mem_badF.mp hi2
    have hw1 : witnessF fg i1 = Classical.choose hex1 := by simp [witnessF, hex1]
    have hw2 : witnessF fg i2 = Classical.choose hex2 := by simp [witnessF, hex2]
    have hspec1 := Classical.choose_spec hex1
    have hspec2 := Classical.choose_spec hex2
    have hkeq : Classical.choose hex1 = Classical.choose hex2 := by rw [← hw1, heq, hw2]
    by_cases hlt : i1 < i2
    · exact absurd (bad_witness_disjoint_f fg hact1 hact2 hlt hspec1.1 hspec1.2.1 hspec1.2.2
        (hkeq ▸ hspec2.1) (hkeq ▸ hspec2.2.1)) id
    · by_cases hgt : i2 < i1
      · exact absurd (bad_witness_disjoint_f fg hact2 hact1 hgt hspec2.1 hspec2.2.1 hspec2.2.2
          (hkeq.symm ▸ hspec1.1) (hkeq.symm ▸ hspec1.2.1)) id
      · omega

theorem badG_length_le_suppF {n : Nat} (fg : FG n) : (badG fg).length ≤ (suppF fg).length := by
  apply length_le_of_inj_on (witnessG fg) (nodup_filter_range n (isBadG fg))
  · intro j hj
    have ⟨hact, hex⟩ := mem_badG.mp hj
    have ⟨hjn, _, _⟩ := mem_actG.mp hact
    have hw : witnessG fg j = Classical.choose hex := by simp [witnessG, hex]
    have ⟨hk_lo, hk_hi, hfk⟩ := Classical.choose_spec hex
    rw [hw]
    have hgj_le : fg.g j ≤ j := fg.l1_hi j hjn
    exact mem_suppF.mpr ⟨by omega, by omega⟩
  · intro j1 hj1 j2 hj2 heq
    have ⟨hact1, hex1⟩ := mem_badG.mp hj1
    have ⟨hact2, hex2⟩ := mem_badG.mp hj2
    have hw1 : witnessG fg j1 = Classical.choose hex1 := by simp [witnessG, hex1]
    have hw2 : witnessG fg j2 = Classical.choose hex2 := by simp [witnessG, hex2]
    have hspec1 := Classical.choose_spec hex1
    have hspec2 := Classical.choose_spec hex2
    have hkeq : Classical.choose hex1 = Classical.choose hex2 := by rw [← hw1, heq, hw2]
    by_cases hlt : j1 < j2
    · exact absurd (bad_witness_disjoint_g fg hact1 hact2 hlt hspec1.1 hspec1.2.1
        (hkeq ▸ hspec2.1) (hkeq ▸ hspec2.2.1) (hkeq ▸ hspec2.2.2)) id
    · by_cases hgt : j2 < j1
      · exact absurd (bad_witness_disjoint_g fg hact2 hact1 hgt hspec2.1 hspec2.2.1
          (hkeq.symm ▸ hspec1.1) (hkeq.symm ▸ hspec1.2.1) (hkeq.symm ▸ hspec1.2.2)) id
      · omega

theorem deg_xyyb_ge {n : Nat} (fg : FG n) : n - 1 ≤ degX fg + degY fg + degYb fg := by
  have := actF_split fg; have := actF_add_suppF fg; have := badF_length_le_suppG fg
  show n - 1 ≤ degX fg + (suppG fg).length + (suppF fg).length; omega

theorem deg_xbyyb_ge {n : Nat} (fg : FG n) : n - 1 ≤ degXb fg + degY fg + degYb fg := by
  have := actG_split fg; have := actG_add_suppG fg; have := badG_length_le_suppF fg
  show n - 1 ≤ degXb fg + (suppG fg).length + (suppF fg).length; omega

theorem deg_tot_ge {n : Nat} (fg : FG n) : n - 1 ≤ degX fg + degY fg + degYb fg + degXb fg := by
  have := deg_xyyb_ge fg; omega

/-- Chapoton (arXiv:1711.05027v1) Conjecture 4.6, all n >= 1. -/
theorem conjecture_4_6 {n : Nat} (fg : FG n) :
    degX fg + degY fg + degYb fg + degXb fg = n - 1 ↔
      degX fg = 0 ∧ degXb fg = 0 ∧ degY fg + degYb fg = n - 1 := by
  have := deg_xyyb_ge fg; have := deg_xbyyb_ge fg; have := degY_add_degYb_le fg
  constructor
  · intro heq; omega
  · intro ⟨hx, hxb, hyy⟩; omega

/-! ## Theorem 3: Exact Equality C_n = Full_n & Non-Crossing Partial Matching Bijection -/

def isC3 {n : Nat} (fg : FG n) : Prop :=
  degX fg + degY fg = n - 1 ∧ degXb fg + degYb fg = n - 1

def isFull {n : Nat} (fg : FG n) : Prop :=
  degX fg = (actF fg).length ∧ degXb fg = (actG fg).length

theorem c3_iff_full {n : Nat} (fg : FG n) : isC3 fg ↔ isFull fg := by
  have huf := degX_add_degYb_le fg
  have hug := degXb_add_degY_le fg
  have hsf := actF_add_suppF fg
  have hsg := actG_add_suppG fg
  have hdf : degYb fg = (suppF fg).length := rfl
  have hdg : degY fg = (suppG fg).length := rfl
  constructor
  · intro ⟨h1, h2⟩; exact ⟨by omega, by omega⟩
  · intro ⟨h1, h2⟩
    have hbadf : (badF fg).length = 0 := by have := actF_split fg; omega
    have hbadg : (badG fg).length = 0 := by have := actG_split fg; omega
    have hpass_f : ∀ i ∈ actF fg, ¬(∃ k, fg.f i + 1 ≤ k ∧ k ≤ fg.f (fg.f i + 1) ∧ fg.g k ≤ i) := by
      intro i hi hex; have := List.length_pos_of_mem (mem_badF.mpr ⟨hi, hex⟩); omega
    have hpass_g : ∀ j ∈ actG fg, ¬(∃ k, fg.g (fg.g j - 1) ≤ k ∧ k ≤ fg.g j - 1 ∧ j ≤ fg.f k) := by
      intro j hj hex; have := List.length_pos_of_mem (mem_badG.mpr ⟨hj, hex⟩); omega
    have hfi_to_g : ∀ i ∈ suppF fg, ∃ b ∈ suppG fg, fg.g b = i + 1 := by
      intro i hi
      have ⟨hin, hfi⟩ := mem_suppF.mp hi
      have hi1n : i + 1 < n := by have := fg.r1_hi i hin; omega
      have hcomp := fg.compat i (i + 1) hin hi1n (by omega)
      have hgi1 : fg.g (i + 1) = i + 1 := by have := fg.l1_hi (i + 1) hi1n; omega
      have ⟨hbn, hgb, hmax⟩ := lastPreG_spec fg hi1n hgi1
      have hact : lastPreG fg (i + 1) ∈ actG fg :=
        mem_actG.mpr ⟨hbn, by omega, fun c hcb hcn => by rw [hgb]; exact hmax c hcb hcn⟩
      by_cases heq : lastPreG fg (i + 1) = i + 1
      · exfalso
        apply hpass_g (lastPreG fg (i + 1)) hact
        exact ⟨i, by rw [heq, hgi1]; exact fg.l1_hi i hin,
          by rw [heq]; omega, by omega⟩
      · have hgt : i + 1 < lastPreG fg (i + 1) := by have := fg.l1_hi (lastPreG fg (i + 1)) hbn; omega
        exact ⟨lastPreG fg (i + 1), mem_suppG.mpr ⟨hbn, by omega⟩, hgb⟩
    have hgj_to_f : ∀ j ∈ suppG fg, ∃ a ∈ suppF fg, fg.f a = j - 1 := by
      intro j hj
      have ⟨hjn, hgj⟩ := mem_suppG.mp hj
      have hj1n : j - 1 < n := by omega
      have hcomp := fg.compat (j - 1) j hj1n hjn (by omega)
      have hfj1 : fg.f (j - 1) = j - 1 := by
        have := fg.r1_hi (j - 1) hj1n; have := fg.r1_lo (j - 1) hj1n; omega
      have ⟨han, hfa, hmin⟩ := firstPreF_spec fg hj1n hfj1
      have hact : firstPreF fg (j - 1) ∈ actF fg :=
        mem_actF.mpr ⟨han, by omega, fun c hca => by rw [hfa]; exact hmin c hca⟩
      by_cases heq : firstPreF fg (j - 1) = j - 1
      · exfalso
        apply hpass_f (firstPreF fg (j - 1)) hact
        exact ⟨j, by rw [heq]; omega,
          by
            have h1 : fg.f (j - 1) + 1 = j := by omega
            have h2 := fg.r1_lo j hjn
            rw [heq, h1]
            exact h2,
          by omega⟩
      · have hlt : firstPreF fg (j - 1) < j - 1 := by have := fg.r1_lo (firstPreF fg (j - 1)) han; omega
        exact ⟨firstPreF fg (j - 1), mem_suppF.mpr ⟨han, by omega⟩, hfa⟩
    have hle1 : (suppF fg).length ≤ (suppG fg).length := by
      let pre := fun i => if h : ∃ b ∈ suppG fg, fg.g b = i + 1 then Classical.choose h else 0
      apply length_le_of_inj_on pre (nodup_filter_range n (isSuppF fg))
      · intro i hi; simp [pre, hfi_to_g i hi]; exact (Classical.choose_spec (hfi_to_g i hi)).1
      · intro i1 hi1 i2 hi2 heq
        have hb1 := (Classical.choose_spec (hfi_to_g i1 hi1)).2
        have hb2 := (Classical.choose_spec (hfi_to_g i2 hi2)).2
        simp [pre, hfi_to_g i1 hi1, hfi_to_g i2 hi2] at heq; rw [heq] at hb1; omega
    have hle2 : (suppG fg).length ≤ (suppF fg).length := by
      let pre := fun j => if h : ∃ a ∈ suppF fg, fg.f a = j - 1 then Classical.choose h else 0
      apply length_le_of_inj_on pre (nodup_filter_range n (isSuppG fg))
      · intro j hj; simp [pre, hgj_to_f j hj]; exact (Classical.choose_spec (hgj_to_f j hj)).1
      · intro j1 hj1 j2 hj2 heq
        have ha1 := (Classical.choose_spec (hgj_to_f j1 hj1)).2
        have ha2 := (Classical.choose_spec (hgj_to_f j2 hj2)).2
        have ⟨_, hgj1⟩ := mem_suppG.mp hj1
        have ⟨_, hgj2⟩ := mem_suppG.mp hj2
        simp [pre, hgj_to_f j1 hj1, hgj_to_f j2 hj2] at heq; rw [heq] at ha1; omega
    have heq_supp : (suppF fg).length = (suppG fg).length := Nat.le_antisymm hle1 hle2
    exact ⟨by omega, by omega⟩

theorem c3_pairing {n : Nat} (fg : FG n) (hc3 : isC3 fg) :
    (∀ i ∈ suppF fg, fg.f i + 1 ∈ suppG fg ∧ fg.g (fg.f i + 1) = i + 1) ∧
    (∀ j ∈ suppG fg, 0 < fg.g j ∧ fg.g j - 1 ∈ suppF fg ∧ fg.f (fg.g j - 1) = j - 1) ∧
    (∀ i1 ∈ suppF fg, ∀ i2 ∈ suppF fg, fg.f i1 = fg.f i2 → i1 = i2) ∧
    (∀ j1 ∈ suppG fg, ∀ j2 ∈ suppG fg, fg.g j1 = fg.g j2 → j1 = j2) := by
  have hfull := (c3_iff_full fg).mp hc3
  have hbadf : (badF fg).length = 0 := by
    have h1 := actF_split fg; change (passF fg).length + (badF fg).length = (actF fg).length at h1
    change (passF fg).length = (actF fg).length ∧ _ at hfull; omega
  have hbadg : (badG fg).length = 0 := by
    have h1 := actG_split fg; change (passG fg).length + (badG fg).length = (actG fg).length at h1
    change _ ∧ (passG fg).length = (actG fg).length at hfull; omega
  have hpass_f : ∀ i ∈ actF fg, ¬(∃ k, fg.f i + 1 ≤ k ∧ k ≤ fg.f (fg.f i + 1) ∧ fg.g k ≤ i) := by
    intro i hi hex; have := List.length_pos_of_mem (mem_badF.mpr ⟨hi, hex⟩); omega
  have hpass_g : ∀ j ∈ actG fg, ¬(∃ k, fg.g (fg.g j - 1) ≤ k ∧ k ≤ fg.g j - 1 ∧ j ≤ fg.f k) := by
    intro j hj hex; have := List.length_pos_of_mem (mem_badG.mpr ⟨hj, hex⟩); omega
  have hgj_to_f : ∀ j ∈ suppG fg, ∃ a ∈ suppF fg, fg.f a = j - 1 := by
    intro j hj
    have ⟨hjn, hgj⟩ := mem_suppG.mp hj
    have hj1n : j - 1 < n := by omega
    have hcomp := fg.compat (j - 1) j hj1n hjn (by omega)
    have hfj1 : fg.f (j - 1) = j - 1 := by
      have := fg.r1_hi (j - 1) hj1n; have := fg.r1_lo (j - 1) hj1n; omega
    have ⟨han, hfa, hmin⟩ := firstPreF_spec fg hj1n hfj1
    have hact : firstPreF fg (j - 1) ∈ actF fg :=
      mem_actF.mpr ⟨han, by omega, fun c hca => by rw [hfa]; exact hmin c hca⟩
    by_cases heq : firstPreF fg (j - 1) = j - 1
    · exfalso
      apply hpass_f (firstPreF fg (j - 1)) hact
      exact ⟨j, by rw [heq]; omega,
        by
          have h1 : fg.f (j - 1) + 1 = j := by omega
          have h2 := fg.r1_lo j hjn
          rw [heq, h1]; exact h2,
        by omega⟩
    · have hlt : firstPreF fg (j - 1) < j - 1 := by have := fg.r1_lo (firstPreF fg (j - 1)) han; omega
      exact ⟨firstPreF fg (j - 1), mem_suppF.mpr ⟨han, by omega⟩, hfa⟩
  have hfi_to_g : ∀ i ∈ suppF fg, ∃ b ∈ suppG fg, fg.g b = i + 1 := by
    intro i hi
    have ⟨hin, hfi⟩ := mem_suppF.mp hi
    have hi1n : i + 1 < n := by have := fg.r1_hi i hin; omega
    have hcomp := fg.compat i (i + 1) hin hi1n (by omega)
    have hgi1 : fg.g (i + 1) = i + 1 := by have := fg.l1_hi (i + 1) hi1n; omega
    have ⟨hbn, hgb, hmax⟩ := lastPreG_spec fg hi1n hgi1
    have hact : lastPreG fg (i + 1) ∈ actG fg :=
      mem_actG.mpr ⟨hbn, by omega, fun c hcb hcn => by rw [hgb]; exact hmax c hcb hcn⟩
    by_cases heq : lastPreG fg (i + 1) = i + 1
    · exfalso
      apply hpass_g (lastPreG fg (i + 1)) hact
      exact ⟨i, by rw [heq, hgi1]; exact fg.l1_hi i hin, by rw [heq]; omega, by omega⟩
    · have hgt : i + 1 < lastPreG fg (i + 1) := by have := fg.l1_hi (lastPreG fg (i + 1)) hbn; omega
      exact ⟨lastPreG fg (i + 1), mem_suppG.mpr ⟨hbn, by omega⟩, hgb⟩
  have hsupp_eq : (suppF fg).length = (suppG fg).length := by
    have h1 := hc3.1; have h2 := hc3.2
    have h3 := actF_add_suppF fg; have h4 := actG_add_suppG fg
    change (passF fg).length + (suppG fg).length = n - 1 at h1
    change (passG fg).length + (suppF fg).length = n - 1 at h2
    change (passF fg).length = (actF fg).length ∧ (passG fg).length = (actG fg).length at hfull
    omega
  let preG := fun j => if h : ∃ a ∈ suppF fg, fg.f a = j - 1 then Classical.choose h else 0
  have hpreG_maps : ∀ j ∈ suppG fg, preG j ∈ suppF fg := by
    intro j hj; simp [preG, hgj_to_f j hj]; exact (Classical.choose_spec (hgj_to_f j hj)).1
  have hpreG_inj : ∀ j1 ∈ suppG fg, ∀ j2 ∈ suppG fg, preG j1 = preG j2 → j1 = j2 := by
    intro j1 hj1 j2 hj2 heq
    have h1 := (Classical.choose_spec (hgj_to_f j1 hj1)).2
    have h2 := (Classical.choose_spec (hgj_to_f j2 hj2)).2
    have ⟨_, hgj1⟩ := mem_suppG.mp hj1
    have ⟨_, hgj2⟩ := mem_suppG.mp hj2
    simp [preG, hgj_to_f j1 hj1, hgj_to_f j2 hj2] at heq; rw [heq] at h1; omega
  have hpreG_surj : ∀ i ∈ suppF fg, ∃ j ∈ suppG fg, preG j = i := by
    intro i hi
    have hact_g_def : ∀ {P : Prop}, (¬P → False) → P := fun h => Classical.byContradiction h
    exact hact_g_def fun hnone => by
      have hsub : ∀ j ∈ suppG fg, preG j ∈ (suppF fg).erase i :=
        fun j hj => (List.mem_erase_of_ne (fun he => hnone ⟨j, hj, he⟩)).mpr (hpreG_maps j hj)
      have hle := length_le_of_inj_on preG (nodup_filter_range n (isSuppG fg)) hsub hpreG_inj
      rw [List.length_erase_of_mem hi] at hle
      change (suppG fg).length ≤ (suppF fg).length - 1 at hle
      have := List.length_pos_of_mem hi; omega
  have hf_maps : ∀ i ∈ suppF fg, fg.f i + 1 ∈ suppG fg := by
    intro i hi
    rcases hpreG_surj i hi with ⟨j, hj, hpre⟩
    have hspec := Classical.choose_spec (hgj_to_f j hj)
    have hfi_eq : fg.f i = j - 1 := by
      have : Classical.choose (hgj_to_f j hj) = i := by simpa [preG, hgj_to_f j hj] using hpre
      rw [← this]; exact hspec.2
    have ⟨_, hgj⟩ := mem_suppG.mp hj
    have : fg.f i + 1 = j := by omega
    rw [this]; exact hj
  have hf_inj : ∀ i1 ∈ suppF fg, ∀ i2 ∈ suppF fg, fg.f i1 = fg.f i2 → i1 = i2 := by
    intro i1 hi1 i2 hi2 hfeq
    exact Classical.byContradiction fun hne => by
      have hcover : ∀ j ∈ suppG fg, j ∈ ((suppF fg).erase i2).map (fun i => fg.f i + 1) := by
        intro j hj
        rcases hgj_to_f j hj with ⟨a, ha, hfa⟩
        have ⟨_, hgj⟩ := mem_suppG.mp hj
        by_cases ha2 : a = i2
        · refine List.mem_map.mpr ⟨i1, (List.mem_erase_of_ne hne).mpr hi1, ?_⟩
          rw [hfeq, ← ha2]; omega
        · exact List.mem_map.mpr ⟨a, (List.mem_erase_of_ne ha2).mpr ha, by omega⟩
      have hle := length_le_of_subset_nodup (nodup_filter_range n (isSuppG fg)) hcover
      simp [List.length_erase_of_mem hi2] at hle
      change (suppG fg).length ≤ (suppF fg).length - 1 at hle
      have := List.length_pos_of_mem hi2; omega
  let preF := fun i => if h : ∃ b ∈ suppG fg, fg.g b = i + 1 then Classical.choose h else 0
  have hpreF_maps : ∀ i ∈ suppF fg, preF i ∈ suppG fg := by
    intro i hi; simp [preF, hfi_to_g i hi]; exact (Classical.choose_spec (hfi_to_g i hi)).1
  have hpreF_inj : ∀ i1 ∈ suppF fg, ∀ i2 ∈ suppF fg, preF i1 = preF i2 → i1 = i2 := by
    intro i1 hi1 i2 hi2 heq
    have h1 := (Classical.choose_spec (hfi_to_g i1 hi1)).2
    have h2 := (Classical.choose_spec (hfi_to_g i2 hi2)).2
    simp [preF, hfi_to_g i1 hi1, hfi_to_g i2 hi2] at heq; rw [heq] at h1; omega
  have hpreF_surj : ∀ j ∈ suppG fg, ∃ i ∈ suppF fg, preF i = j := by
    intro j hj
    exact Classical.byContradiction fun hnone => by
      have hsub : ∀ i ∈ suppF fg, preF i ∈ (suppG fg).erase j :=
        fun i hi => (List.mem_erase_of_ne (fun he => hnone ⟨i, hi, he⟩)).mpr (hpreF_maps i hi)
      have hle := length_le_of_inj_on preF (nodup_filter_range n (isSuppF fg)) hsub hpreF_inj
      rw [List.length_erase_of_mem hj] at hle
      change (suppF fg).length ≤ (suppG fg).length - 1 at hle
      have := List.length_pos_of_mem hj; omega
  have hg_inj : ∀ j1 ∈ suppG fg, ∀ j2 ∈ suppG fg, fg.g j1 = fg.g j2 → j1 = j2 := by
    intro j1 hj1 j2 hj2 hgeq
    exact Classical.byContradiction fun hne => by
      have hcover : ∀ i ∈ suppF fg, i ∈ ((suppG fg).erase j2).map (fun j => fg.g j - 1) := by
        intro i hi
        rcases hfi_to_g i hi with ⟨b, hb, hgb⟩
        by_cases hb2 : b = j2
        · refine List.mem_map.mpr ⟨j1, (List.mem_erase_of_ne hne).mpr hj1, ?_⟩
          rw [hgeq, ← hb2]; omega
        · exact List.mem_map.mpr ⟨b, (List.mem_erase_of_ne hb2).mpr hb, by omega⟩
      have hle := length_le_of_subset_nodup (nodup_filter_range n (isSuppF fg)) hcover
      simp [List.length_erase_of_mem hj2] at hle
      change (suppF fg).length ≤ (suppG fg).length - 1 at hle
      have := List.length_pos_of_mem hj2; omega
  have hle_point : ∀ i ∈ suppF fg, fg.f i + 1 ≤ preF i := by
    intro i hi
    have ⟨hin, hfi⟩ := mem_suppF.mp hi
    have hbm : preF i ∈ suppG fg := hpreF_maps i hi
    have hgb : fg.g (preF i) = i + 1 := by
      have : preF i = Classical.choose (hfi_to_g i hi) := by simp [preF, hfi_to_g i hi]
      rw [this]; exact (Classical.choose_spec (hfi_to_g i hi)).2
    have ⟨hbn, _⟩ := mem_suppG.mp hbm
    have hact_b : preF i ∈ actG fg :=
      mem_actG.mpr ⟨hbn, by omega, fun c hcb hcn hgc =>
        absurd (hg_inj c (mem_suppG.mpr ⟨hcn, by omega⟩) (preF i) hbm hgc) (by omega)⟩
    have hno := hpass_g (preF i) hact_b
    exact Classical.byContradiction fun hlt =>
      hno ⟨i, by rw [hgb]; exact fg.l1_hi i hin, by omega, by omega⟩
  have hsum_eq : listSum (suppF fg) (fun i => fg.f i + 1) = listSum (suppF fg) preF := by
    have hs1 : listSum (suppF fg) (fun i => fg.f i + 1) = listSum (suppG fg) id :=
      listSum_map_bij (fun i => fg.f i + 1) id
        (nodup_filter_range n (isSuppF fg)) (nodup_filter_range n (isSuppG fg))
        hf_maps (fun i1 hi1 i2 hi2 h => hf_inj i1 hi1 i2 hi2 (by omega))
        (fun j hj => by
          rcases hgj_to_f j hj with ⟨a, ha, hfa⟩
          have ⟨_, hgj⟩ := mem_suppG.mp hj
          exact ⟨a, ha, by omega⟩)
    have hs2 : listSum (suppF fg) preF = listSum (suppG fg) id :=
      listSum_map_bij preF id
        (nodup_filter_range n (isSuppF fg)) (nodup_filter_range n (isSuppG fg))
        hpreF_maps hpreF_inj hpreF_surj
    exact Eq.trans hs1 hs2.symm
  have hpoint_eq : ∀ i ∈ suppF fg, fg.f i + 1 = preF i :=
    listSum_eq_imp_eq hle_point hsum_eq
  refine ⟨?_, ?_, hf_inj, hg_inj⟩
  · intro i hi
    refine ⟨hf_maps i hi, ?_⟩
    rw [hpoint_eq i hi]
    have : preF i = Classical.choose (hfi_to_g i hi) := by simp [preF, hfi_to_g i hi]
    rw [this]; exact (Classical.choose_spec (hfi_to_g i hi)).2
  · intro j hj
    rcases hgj_to_f j hj with ⟨a, ha, hfa⟩
    have ⟨_, hgj⟩ := mem_suppG.mp hj
    have heq_j : fg.f a + 1 = j := by omega
    have hga : fg.g j = a + 1 := by
      rw [← heq_j, hpoint_eq a ha]
      have : preF a = Classical.choose (hfi_to_g a ha) := by simp [preF, hfi_to_g a ha]
      rw [this]; exact (Classical.choose_spec (hfi_to_g a ha)).2
    have : fg.g j - 1 = a := by omega
    refine ⟨by omega, ?_⟩
    rw [this]
    exact ⟨ha, hfa⟩

theorem c3_noncrossing {n : Nat} (fg : FG n) (hc3 : isC3 fg) :
    ∀ i1 ∈ suppF fg, ∀ i2 ∈ suppF fg,
      (i1 ≠ i2 → fg.f i1 ≠ fg.f i2 ∧ i1 ≠ fg.f i2 ∧ fg.f i1 ≠ i2) ∧
      (i1 < i2 → i2 < fg.f i1 → fg.f i2 < fg.f i1) := by
  have ⟨_, _, hf_inj, _⟩ := c3_pairing fg hc3
  intro i1 hi1 i2 hi2
  have ⟨h1n, _⟩ := mem_suppF.mp hi1
  have ⟨h2n, _⟩ := mem_suppF.mp hi2
  constructor
  · intro hne
    exact ⟨fun h => hne (hf_inj i1 hi1 i2 hi2 h),
      fun h => not_in_im_f_of_supp fg hi1 i2 h2n h.symm,
      fun h => not_in_im_f_of_supp fg hi2 i1 h1n h⟩
  · intro hlt hmid
    have hle := fg.r2 i1 i2 h1n hlt (by omega)
    have hne_f : fg.f i1 ≠ fg.f i2 := fun h => by have := hf_inj i1 hi1 i2 hi2 h; omega
    omega

/-! ## Converse: Every Non-Crossing Partial Matching Yields a C_n Interval -/

structure NCMatching (n : Nat) where
  hn : 1 ≤ n
  pairs : List (Nat × Nat)
  in_bounds : ∀ p ∈ pairs, p.1 < p.2 ∧ p.2 + 1 < n
  disjoint : ∀ p1 ∈ pairs, ∀ p2 ∈ pairs, p1 ≠ p2 →
    p1.1 ≠ p2.1 ∧ p1.1 ≠ p2.2 ∧ p1.2 ≠ p2.1 ∧ p1.2 ≠ p2.2
  noncrossing : ∀ p1 ∈ pairs, ∀ p2 ∈ pairs,
    p1.1 < p2.1 → p2.1 < p1.2 → p2.2 < p1.2
  nodup : pairs.Nodup

def fFromM {n : Nat} (M : NCMatching n) (i : Nat) : Nat :=
  match M.pairs.find? (fun p => decide (p.1 = i)) with
  | some p => p.2
  | none => i

def gFromM {n : Nat} (M : NCMatching n) (j : Nat) : Nat :=
  match M.pairs.find? (fun p => decide (p.2 + 1 = j)) with
  | some p => p.1 + 1
  | none => j

theorem fFromM_of_mem {n : Nat} (M : NCMatching n) {p : Nat × Nat} (hp : p ∈ M.pairs) :
    fFromM M p.1 = p.2 := by
  unfold fFromM
  cases hf : M.pairs.find? (fun q => decide (q.1 = p.1)) with
  | none =>
    have := List.find?_eq_none.mp hf p hp; simp at this
  | some q =>
    have hq_mem : q ∈ M.pairs := List.mem_of_find?_eq_some hf
    have hq_eq : q.1 = p.1 := by simpa using List.find?_some hf
    by_cases hqp : q = p
    · rw [hqp]
    · exact absurd hq_eq (M.disjoint q hq_mem p hp hqp).1

theorem gFromM_of_mem {n : Nat} (M : NCMatching n) {p : Nat × Nat} (hp : p ∈ M.pairs) :
    gFromM M (p.2 + 1) = p.1 + 1 := by
  unfold gFromM
  cases hf : M.pairs.find? (fun q => decide (q.2 + 1 = p.2 + 1)) with
  | none =>
    have := List.find?_eq_none.mp hf p hp; simp at this
  | some q =>
    have hq_mem : q ∈ M.pairs := List.mem_of_find?_eq_some hf
    have hq_eq : q.2 = p.2 := by
      have : q.2 + 1 = p.2 + 1 := by simpa using List.find?_some hf
      omega
    by_cases hqp : q = p
    · rw [hqp]
    · exact absurd hq_eq (M.disjoint q hq_mem p hp hqp).2.2.2

theorem fFromM_eq_self_or_mem {n : Nat} (M : NCMatching n) (i : Nat) :
    fFromM M i = i ∨ ∃ p ∈ M.pairs, p.1 = i ∧ fFromM M i = p.2 := by
  unfold fFromM
  cases hf : M.pairs.find? (fun q => decide (q.1 = i)) with
  | none => left; rfl
  | some q => right; exact ⟨q, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf, rfl⟩

theorem gFromM_eq_self_or_mem {n : Nat} (M : NCMatching n) (j : Nat) :
    gFromM M j = j ∨ ∃ p ∈ M.pairs, p.2 + 1 = j ∧ gFromM M j = p.1 + 1 := by
  unfold gFromM
  cases hf : M.pairs.find? (fun q => decide (q.2 + 1 = j)) with
  | none => left; rfl
  | some q => right; exact ⟨q, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf, rfl⟩

def fgFromMatching {n : Nat} (M : NCMatching n) : FG n where
  f := fFromM M
  g := gFromM M
  hn := M.hn
  r1_lo := by
    intro i _
    rcases fFromM_eq_self_or_mem M i with h | ⟨p, hp, h1, h2⟩
    · omega
    · have := M.in_bounds p hp; omega
  r1_hi := by
    intro i hin
    rcases fFromM_eq_self_or_mem M i with h | ⟨p, hp, _, h2⟩
    · omega
    · have := M.in_bounds p hp; omega
  r2 := by
    intro i b _ hib hbf
    rcases fFromM_eq_self_or_mem M i with hi | ⟨p1, hp1, h1a, h1b⟩
    · omega
    · rcases fFromM_eq_self_or_mem M b with hb | ⟨p2, hp2, h2a, h2b⟩
      · omega
      · by_cases hbe : b = p1.2
        · exfalso; exact (M.disjoint p1 hp1 p2 hp2 (fun he => by subst he; omega)).2.2.1 (by omega)
        · have hnc := M.noncrossing p1 hp1 p2 hp2 (by omega) (by omega); omega
  l1_hi := by
    intro j _
    rcases gFromM_eq_self_or_mem M j with h | ⟨p, hp, h1, h2⟩
    · omega
    · have := M.in_bounds p hp; omega
  l2 := by
    intro a j _ hga haj
    rcases gFromM_eq_self_or_mem M j with hj | ⟨p1, hp1, h1a, h1b⟩
    · omega
    · rcases gFromM_eq_self_or_mem M a with ha | ⟨p2, hp2, h2a, h2b⟩
      · omega
      · have hne_p : p1 ≠ p2 := fun he => by subst he; have := M.in_bounds p1 hp1; omega
        have hd := M.disjoint p1 hp1 p2 hp2 hne_p
        by_cases hcase : p1.1 < p2.1
        · omega
        · have hnc := M.noncrossing p2 hp2 p1 hp1 (by omega) (by omega); omega
  compat := by
    intro i j _ _ hij
    rcases fFromM_eq_self_or_mem M i with hi | ⟨p1, hp1, h1a, h1b⟩
    · left; omega
    · rcases gFromM_eq_self_or_mem M j with hj | ⟨p2, hp2, h2a, h2b⟩
      · right; omega
      · by_cases hjp : j ≤ p1.2
        · by_cases hpe : p1 = p2
          · subst hpe; omega
          · have hd := M.disjoint p1 hp1 p2 hp2 hpe
            by_cases hcmp : p1.1 < p2.1
            · right; omega
            · have hnc := M.noncrossing p2 hp2 p1 hp1 (by omega) (by omega); omega
        · left; omega

theorem fgFromMatching_is_c3 {n : Nat} (M : NCMatching n) :
    let fg := fgFromMatching M
    isC3 fg ∧ degY fg = M.pairs.length ∧ degYb fg = M.pairs.length ∧
    degX fg = (n - 1) - M.pairs.length ∧ degXb fg = (n - 1) - M.pairs.length := by
  intro fg
  have hf_def : ∀ x, fg.f x = fFromM M x := fun _ => rfl
  have hg_def : ∀ x, fg.g x = gFromM M x := fun _ => rfl
  have hfull : isFull fg := by
    have hno_badf : ∀ i ∈ badF fg, False := by
      intro i hi
      have ⟨hact, k, hk_lo, hk_hi, hgk⟩ := mem_badF.mp hi
      have ⟨hin, hp1n, hmin⟩ := mem_actF.mp hact
      simp only [hg_def] at hgk
      simp only [hf_def] at hk_lo hk_hi hmin hp1n
      rcases gFromM_eq_self_or_mem M k with hk_eq | ⟨p2, hp2, h2a, h2b⟩
      · rw [hk_eq] at hgk
        have : i ≤ fFromM M i := fg.r1_lo i hin; omega
      · rw [h2b] at hgk
        have hp2_in := M.in_bounds p2 hp2
        rcases fFromM_eq_self_or_mem M i with hfi_self | ⟨p1, hp1, h1a, h1b⟩
        · rw [hfi_self] at hk_lo hk_hi hmin
          rcases fFromM_eq_self_or_mem M (i + 1) with hfp_self | ⟨p3, hp3, h3a, h3b⟩
          · rw [hfp_self] at hk_hi
            have hf2 : fFromM M p2.1 = i := by rw [fFromM_of_mem M hp2]; omega
            exact hmin p2.1 (by omega) hf2
          · rw [h3b] at hk_hi
            by_cases heq23 : p2 = p3
            · subst heq23; omega
            · by_cases hp2i : p2.2 = i
              · have hf2 : fFromM M p2.1 = i := by rw [fFromM_of_mem M hp2]; exact hp2i
                exact hmin p2.1 (by omega) hf2
              · have hne23 := M.disjoint p2 hp2 p3 hp3 heq23
                have hnc := M.noncrossing p2 hp2 p3 hp3 (by omega) (by omega); omega
        · rw [h1b] at hk_lo hk_hi
          have hp1_in := M.in_bounds p1 hp1
          rcases fFromM_eq_self_or_mem M (p1.2 + 1) with hfp_self | ⟨p3, hp3, h3a, h3b⟩
          · rw [hfp_self] at hk_hi
            have heq12 : p1 = p2 := Classical.byContradiction fun hne =>
              (M.disjoint p1 hp1 p2 hp2 hne).2.2.2 (by omega)
            subst heq12; omega
          · rw [h3b] at hk_hi
            have hne12 : p1 ≠ p2 := fun he => by subst he; omega
            have hd12 := M.disjoint p1 hp1 p2 hp2 hne12
            have hp3_in := M.in_bounds p3 hp3
            by_cases heq23 : p2 = p3
            · subst heq23; omega
            · have hd23 := M.disjoint p2 hp2 p3 hp3 heq23
              by_cases hcmp : p2.1 < p1.1
              · have hnc := M.noncrossing p2 hp2 p3 hp3 (by omega) (by omega); omega
              · omega
    have hno_badg : ∀ j ∈ badG fg, False := by
      intro j hj
      have ⟨hact, k, hk_lo, hk_hi, hfk⟩ := mem_badG.mp hj
      have ⟨hjn, hgj_pos, hmax⟩ := mem_actG.mp hact
      have hgj_le : gFromM M j ≤ j := fg.l1_hi j hjn
      simp only [hf_def] at hfk
      simp only [hg_def] at hk_lo hk_hi hmax hgj_pos
      rcases fFromM_eq_self_or_mem M k with hk_eq | ⟨p2, hp2, h2a, h2b⟩
      · rw [hk_eq] at hfk; omega
      · rw [h2b] at hfk
        have hp2_in := M.in_bounds p2 hp2
        rcases gFromM_eq_self_or_mem M j with hgj_self | ⟨p1, hp1, h1a, h1b⟩
        · rw [hgj_self] at hk_lo hk_hi hmax
          rcases gFromM_eq_self_or_mem M (j - 1) with hgq_self | ⟨p3, hp3, h3a, h3b⟩
          · rw [hgq_self] at hk_lo
            have hgv : gFromM M (p2.2 + 1) = j := by rw [gFromM_of_mem M hp2]; omega
            exact hmax (p2.2 + 1) (by omega) (by omega) hgv
          · rw [h3b] at hk_lo
            have hp3_in := M.in_bounds p3 hp3
            by_cases heq23 : p2 = p3
            · subst heq23; omega
            · by_cases hp2j : p2.1 = j - 1
              · have hgv : gFromM M (p2.2 + 1) = j := by rw [gFromM_of_mem M hp2]; omega
                exact hmax (p2.2 + 1) (by omega) (by omega) hgv
              · have hne23 := M.disjoint p2 hp2 p3 hp3 heq23
                by_cases hcmp : p2.1 < p3.1
                · have := M.noncrossing p2 hp2 p3 hp3 hcmp (by omega); omega
                · have := M.noncrossing p3 hp3 p2 hp2 (by omega) (by omega); omega
        · rw [h1b] at hk_lo hk_hi
          have hp1_in := M.in_bounds p1 hp1
          have hsub : p1.1 + 1 - 1 = p1.1 := by omega
          rw [hsub] at hk_lo hk_hi
          rcases gFromM_eq_self_or_mem M p1.1 with hgq_self | ⟨p3, hp3, h3a, h3b⟩
          · rw [hgq_self] at hk_lo
            have heq12 : p1 = p2 := Classical.byContradiction fun hne =>
              (M.disjoint p1 hp1 p2 hp2 hne).1 (by omega)
            subst heq12; omega
          · rw [h3b] at hk_lo
            have hne12 : p1 ≠ p2 := fun he => by subst he; omega
            have hd12 := M.disjoint p1 hp1 p2 hp2 hne12
            have hp3_in := M.in_bounds p3 hp3
            by_cases heq23 : p2 = p3
            · subst heq23; omega
            · have hd23 := M.disjoint p2 hp2 p3 hp3 heq23
              by_cases hcmp : p2.1 < p1.1
              · have hnc := M.noncrossing p3 hp3 p2 hp2 (by omega) (by omega); omega
              · omega
    have hbf0 : (badF fg).length = 0 := by
      cases h : badF fg with
      | nil => rfl
      | cons a _ => exact absurd (by simp [h] : a ∈ badF fg) (hno_badf a)
    have hbg0 : (badG fg).length = 0 := by
      cases h : badG fg with
      | nil => rfl
      | cons a _ => exact absurd (by simp [h] : a ∈ badG fg) (hno_badg a)
    exact ⟨by have := actF_split fg; omega, by have := actG_split fg; omega⟩
  have hc3 : isC3 fg := (c3_iff_full fg).mpr hfull
  have hlen_f : (suppF fg).length = M.pairs.length := by
    apply Nat.le_antisymm
    · apply length_le_of_inj_on (fun i => (i, fg.f i)) (nodup_filter_range n (isSuppF fg))
      · intro i hi
        have ⟨_, hfi⟩ := mem_suppF.mp hi
        rcases fFromM_eq_self_or_mem M i with hself | ⟨p, hp, h1, h2⟩
        · exact absurd hself (by change fg.f i ≠ i; omega)
        · have : (i, fg.f i) = p := by cases p; exact Prod.ext h1.symm (by simpa [hf_def] using h2)
          rw [this]; exact hp
      · intro _ _ _ _ heq; exact congrArg Prod.fst heq
    · apply length_le_of_inj_on Prod.fst M.nodup
      · intro p hp
        have ⟨hlt, hhi⟩ := M.in_bounds p hp
        exact mem_suppF.mpr ⟨by omega, by change p.1 < fFromM M p.1; rw [fFromM_of_mem M hp]; exact hlt⟩
      · intro p1 hp1 p2 hp2 heq
        exact Classical.byContradiction fun hne =>
          (M.disjoint p1 hp1 p2 hp2 hne).1 heq
  have hlen_g : (suppG fg).length = (suppF fg).length := by
    have h1 := hc3.1; have h2 := hc3.2
    have h3 := actF_add_suppF fg; have h4 := actG_add_suppG fg
    change (passF fg).length + (suppG fg).length = n - 1 at h1
    change (passG fg).length + (suppF fg).length = n - 1 at h2
    change (passF fg).length = (actF fg).length ∧ (passG fg).length = (actG fg).length at hfull
    omega
  refine ⟨hc3, ?_, hlen_f, ?_, ?_⟩
  · show (suppG fg).length = M.pairs.length; rw [hlen_g, hlen_f]
  · have := hc3.1; show degX fg = (n - 1) - M.pairs.length
    change degX fg + (suppG fg).length = n - 1 at this; omega
  · have := hc3.2; show degXb fg = (n - 1) - M.pairs.length
    change degXb fg + (suppF fg).length = n - 1 at this; omega

/-! ## Theorem 4: Antichain Property of C_n in Int(Tam_n) -/

theorem c3_antichain {n : Nat} (fg1 fg2 : FG n)
    (hc1 : isC3 fg1) (hc2 : isC3 fg2)
    (hf_le : ∀ i, i < n → fg1.f i ≤ fg2.f i)
    (hg_le : ∀ j, j < n → fg1.g j ≤ fg2.g j) :
    (∀ i, i < n → fg1.f i = fg2.f i) ∧ (∀ j, j < n → fg1.g j = fg2.g j) := by
  have ⟨hp1f, hp1g, h1inj, _⟩ := c3_pairing fg1 hc1
  have ⟨hp2f, hp2g, h2inj, _⟩ := c3_pairing fg2 hc2
  have hsf_sub : ∀ i ∈ suppF fg1, i ∈ suppF fg2 := by
    intro i hi
    have ⟨hin, hfi⟩ := mem_suppF.mp hi
    exact mem_suppF.mpr ⟨hin, Nat.lt_of_lt_of_le hfi (hf_le i hin)⟩
  have hsg_sub : ∀ j ∈ suppG fg2, j ∈ suppG fg1 := by
    intro j hj
    have ⟨hjn, hgj⟩ := mem_suppG.mp hj
    exact mem_suppG.mpr ⟨hjn, Nat.lt_of_le_of_lt (hg_le j hjn) hgj⟩
  have hlen1 := length_le_of_subset_nodup (nodup_filter_range n (isSuppF fg1)) hsf_sub
  have hlen2 := length_le_of_subset_nodup (nodup_filter_range n (isSuppG fg2)) hsg_sub
  have hfull1 := (c3_iff_full fg1).mp hc1
  have hfull2 := (c3_iff_full fg2).mp hc2
  have heq1 : (suppF fg1).length = (suppG fg1).length := by
    have h1 := hc1.1; have h2 := hc1.2
    have h3 := actF_add_suppF fg1; have h4 := actG_add_suppG fg1
    change degX fg1 = (actF fg1).length ∧ degXb fg1 = (actG fg1).length at hfull1
    change degX fg1 + (suppG fg1).length = n - 1 at h1
    change degXb fg1 + (suppF fg1).length = n - 1 at h2
    omega
  have heq2 : (suppF fg2).length = (suppG fg2).length := by
    have h1 := hc2.1; have h2 := hc2.2
    have h3 := actF_add_suppF fg2; have h4 := actG_add_suppG fg2
    change degX fg2 = (actF fg2).length ∧ degXb fg2 = (actG fg2).length at hfull2
    change degX fg2 + (suppG fg2).length = n - 1 at h1
    change degXb fg2 + (suppF fg2).length = n - 1 at h2
    omega
  have hlen_f_eq : (suppF fg1).length = (suppF fg2).length := by
    change (suppF fg1).length ≤ (suppF fg2).length at hlen1
    change (suppG fg2).length ≤ (suppG fg1).length at hlen2
    omega
  have hlen_g_eq : (suppG fg1).length = (suppG fg2).length := by
    change (suppF fg1).length ≤ (suppF fg2).length at hlen1
    change (suppG fg2).length ≤ (suppG fg1).length at hlen2
    omega
  have hsf_iff : ∀ i, i ∈ suppF fg1 ↔ i ∈ suppF fg2 := by
    intro i
    constructor
    · exact hsf_sub i
    · intro hi2
      exact Classical.byContradiction fun hnot => by
        have hsub' : ∀ x ∈ suppF fg1, x ∈ (suppF fg2).erase i :=
          fun x hx => (List.mem_erase_of_ne (fun he => hnot (by rw [← he]; exact hx))).mpr (hsf_sub x hx)
        have hle := length_le_of_subset_nodup (nodup_filter_range n (isSuppF fg1)) hsub'
        rw [List.length_erase_of_mem hi2] at hle
        change (suppF fg1).length ≤ (suppF fg2).length - 1 at hle
        have := List.length_pos_of_mem hi2; omega
  have hsg_iff : ∀ j, j ∈ suppG fg1 ↔ j ∈ suppG fg2 := by
    intro j
    constructor
    · intro hj1
      exact Classical.byContradiction fun hnot => by
        have hsub' : ∀ x ∈ suppG fg2, x ∈ (suppG fg1).erase j :=
          fun x hx => (List.mem_erase_of_ne (fun he => hnot (by rw [← he]; exact hx))).mpr (hsg_sub x hx)
        have hle := length_le_of_subset_nodup (nodup_filter_range n (isSuppG fg2)) hsub'
        rw [List.length_erase_of_mem hj1] at hle
        change (suppG fg2).length ≤ (suppG fg1).length - 1 at hle
        have := List.length_pos_of_mem hj1; omega
    · exact hsg_sub j
  have hsum_f : listSum (suppF fg1) (fun i => fg1.f i + 1) =
      listSum (suppF fg1) (fun i => fg2.f i + 1) := by
    have hs1 : listSum (suppF fg1) (fun i => fg1.f i + 1) = listSum (suppG fg1) id :=
      listSum_map_bij (fun i => fg1.f i + 1) id
        (nodup_filter_range n (isSuppF fg1)) (nodup_filter_range n (isSuppG fg1))
        (fun i hi => (hp1f i hi).1)
        (fun i1 hi1 i2 hi2 h => h1inj i1 hi1 i2 hi2 (by omega))
        (fun j hj => ⟨fg1.g j - 1, (hp1g j hj).2.1,
          by have := (mem_suppG.mp hj).2; have := (hp1g j hj).2.2; omega⟩)
    have hs2 : listSum (suppF fg1) (fun i => fg2.f i + 1) = listSum (suppG fg1) id :=
      listSum_map_bij (fun i => fg2.f i + 1) id
        (nodup_filter_range n (isSuppF fg1)) (nodup_filter_range n (isSuppG fg1))
        (fun i hi => (hsg_iff _).mpr (hp2f i ((hsf_iff i).mp hi)).1)
        (fun i1 hi1 i2 hi2 h => h2inj i1 ((hsf_iff i1).mp hi1) i2 ((hsf_iff i2).mp hi2) (by omega))
        (fun j hj => by
          have hj2 := (hsg_iff j).mp hj
          exact ⟨fg2.g j - 1, (hsf_iff _).mpr (hp2g j hj2).2.1,
            by have := (mem_suppG.mp hj2).2; have := (hp2g j hj2).2.2; omega⟩)
    exact Eq.trans hs1 hs2.symm
  have hf_eq_on_supp : ∀ i ∈ suppF fg1, fg1.f i = fg2.f i := by
    have h := listSum_eq_imp_eq
      (fun i hi => Nat.add_le_add_right (hf_le i (mem_suppF.mp hi).1) 1) hsum_f
    intro i hi; have := h i hi; omega
  have hf_eq_all : ∀ i, i < n → fg1.f i = fg2.f i := by
    intro i hin
    by_cases hs : i ∈ suppF fg1
    · exact hf_eq_on_supp i hs
    · have hnot2 : i ∉ suppF fg2 := fun h2 => hs ((hsf_iff i).mpr h2)
      have h1 : fg1.f i = i := by
        have := fg1.r1_lo i hin; by_cases hlt : i < fg1.f i
        · exact absurd (mem_suppF.mpr ⟨hin, hlt⟩) hs
        · omega
      have h2 : fg2.f i = i := by
        have := fg2.r1_lo i hin; by_cases hlt : i < fg2.f i
        · exact absurd (mem_suppF.mpr ⟨hin, hlt⟩) hnot2
        · omega
      omega
  have hg_eq_all : ∀ j, j < n → fg1.g j = fg2.g j := by
    intro j hjn
    by_cases hs : j ∈ suppG fg1
    · have hj2 := (hsg_iff j).mp hs
      have ⟨hpos1, ha1, hfa1⟩ := hp1g j hs
      have ⟨hpos2, ha2, hfa2⟩ := hp2g j hj2
      have hfa_eq : fg1.f (fg2.g j - 1) = j - 1 := by
        rw [hf_eq_all (fg2.g j - 1) (mem_suppF.mp ((hsf_iff _).mpr ha2)).1]; exact hfa2
      have ha1_eq := h1inj (fg1.g j - 1) ha1 (fg2.g j - 1) ((hsf_iff _).mpr ha2) (by rw [hfa1, hfa_eq])
      omega
    · have hnot2 : j ∉ suppG fg2 := fun h2 => hs ((hsg_iff j).mpr h2)
      have h1 : fg1.g j = j := by
        have := fg1.l1_hi j hjn; by_cases hlt : fg1.g j < j
        · exact absurd (mem_suppG.mpr ⟨hjn, hlt⟩) hs
        · omega
      have h2 : fg2.g j = j := by
        have := fg2.l1_hi j hjn; by_cases hlt : fg2.g j < j
        · exact absurd (mem_suppG.mpr ⟨hjn, hlt⟩) hnot2
        · omega
      omega
  exact ⟨hf_eq_all, hg_eq_all⟩

end TamariValence
