import Mathlib

abbrev Cell := ℤ × ℤ

inductive Kind | Ih | J0 | J2 | Sh | Sv | Zv | J3 | T0 | T3
  deriving DecidableEq

def Kind.cells : Kind → Finset Cell
  | .Ih => {(0,0), (1,0), (2,0), (3,0)}
  | .J0 => {(0,0), (1,0), (2,0), (0,1)}
  | .J2 => {(0,1), (1,1), (2,1), (2,0)}
  | .Sh => {(0,0), (1,0), (1,1), (2,1)}
  | .Sv => {(1,0), (0,1), (1,1), (0,2)}
  | .Zv => {(0,0), (0,1), (1,1), (1,2)}
  | .J3 => {(0,0), (1,0), (1,1), (1,2)}
  | .T0 => {(0,0), (1,0), (2,0), (1,1)}
  | .T3 => {(1,0), (0,1), (1,1), (1,2)}

structure Placed where
  kind : Kind
  pos : Cell
  deriving DecidableEq

def Placed.cells (t : Placed) : Finset Cell :=
  t.kind.cells.image (· + t.pos)

def board (W H : ℕ) : Finset Cell :=
  Finset.Ico 0 (W : ℤ) ×ˢ Finset.Ico 0 (H : ℤ)

structure IsTiling (W H : ℕ) (T : Finset Placed) : Prop where
  disjoint : (T : Set Placed).PairwiseDisjoint Placed.cells
  cover : T.biUnion Placed.cells = board W H

variable {W H : ℕ} {T : Finset Placed}

lemma IsTiling.exists_tile (h : IsTiling W H T) {c : Cell}
    (hc : c ∈ board W H) : ∃ t ∈ T, c ∈ t.cells := by
  rw [← h.cover] at hc
  exact Finset.mem_biUnion.mp hc

lemma IsTiling.tile_unique (h : IsTiling W H T) {s t : Placed}
    (hs : s ∈ T) (ht : t ∈ T) {c : Cell}
    (hcs : c ∈ s.cells) (hct : c ∈ t.cells) : s = t :=
  h.disjoint.elim_finset hs ht c hcs hct

/-- 隣り合うマス a, b の間が境界 -/
def IsBoundary (T : Finset Placed) (a b : Cell) : Prop :=
  ∀ t ∈ T, a ∈ t.cells → b ∉ t.cells

/-- 上右上 -/
def PatA (W H : ℕ) (T : Finset Placed) (l y : ℤ) : Prop :=
  0 ≤ l ∧ l + 1 ≤ W ∧ 0 ≤ y ∧ y + 2 ≤ H ∧
  IsBoundary T (l - 1, y) (l, y) ∧ IsBoundary T (l, y) (l, y + 1) ∧
  IsBoundary T (l, y + 1) (l + 1, y + 1)

/-- 上上 -/
def PatB (W H : ℕ) (T : Finset Placed) (l y : ℤ) : Prop :=
  0 ≤ l ∧ l ≤ W ∧ 0 ≤ y ∧ y + 2 ≤ H ∧
  IsBoundary T (l - 1, y) (l, y) ∧ IsBoundary T (l - 1, y + 1) (l, y + 1)

/-- 上右右上 -/
def PatC (W H : ℕ) (T : Finset Placed) (l y : ℤ) : Prop :=
  0 ≤ l ∧ l + 2 ≤ W ∧ 0 ≤ y ∧ y + 2 ≤ H ∧
  IsBoundary T (l - 1, y) (l, y) ∧ IsBoundary T (l, y) (l, y + 1) ∧
  IsBoundary T (l + 1, y) (l + 1, y + 1) ∧ IsBoundary T (l + 1, y + 1) (l + 2, y + 1)

/-- 下右右下 -/
def PatD (W H : ℕ) (T : Finset Placed) (l y : ℤ) : Prop :=
  0 ≤ l ∧ l + 2 ≤ W ∧ 2 ≤ y ∧ y ≤ H ∧
  IsBoundary T (l - 1, y - 1) (l, y - 1) ∧
  IsBoundary T (l, y - 2) (l, y - 1) ∧
  IsBoundary T (l + 1, y - 2) (l + 1, y - 1) ∧
  IsBoundary T (l + 1, y - 2) (l + 2, y - 2)

/-- 右端が r の禁止形はない -/
def NoPatAt (W H : ℕ) (T : Finset Placed) (r : ℤ) : Prop :=
  (∀ y, ¬ PatA W H T (r - 1) y) ∧
  (Odd r → ∀ y, ¬ PatB W H T r y) ∧
  (Even r → ∀ y, ¬ PatC W H T (r - 2) y) ∧
  (Even r → ∀ y, ¬ PatD W H T (r - 2) y)

lemma Placed.mem_cells {t : Placed} {c : Cell} :
    c ∈ t.cells ↔ c - t.pos ∈ t.kind.cells := by
  unfold Placed.cells
  rw [Finset.mem_image]
  constructor
  · rintro ⟨d, hd, rfl⟩; simpa using hd
  · intro hc; exact ⟨_, hc, sub_add_cancel c t.pos⟩

macro "solve_mem" hk:ident hp:ident : tactic =>
  `(tactic| (
    rw [Placed.mem_cells, $hk:ident, $hp:ident]
    simp only [Kind.cells, Finset.mem_insert, Finset.mem_singleton,
      Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
    omega))

namespace Placed
variable {t : Placed} {a b : ℤ}

lemma mem_Ih (hk : t.kind = .Ih) (hp : t.pos = (a, b)) (x z : ℤ) :
    (x, z) ∈ t.cells ↔ z = b ∧ a ≤ x ∧ x ≤ a + 3 := by
  solve_mem hk hp

lemma mem_J0 (hk : t.kind = .J0) (hp : t.pos = (a, b)) (x z : ℤ) :
    (x, z) ∈ t.cells ↔
      (z = b ∧ a ≤ x ∧ x ≤ a + 2) ∨ (z = b + 1 ∧ x = a) := by
  solve_mem hk hp

lemma mem_J2 (hk : t.kind = .J2) (hp : t.pos = (a, b)) (x z : ℤ) :
    (x, z) ∈ t.cells ↔
      (z = b + 1 ∧ a ≤ x ∧ x ≤ a + 2) ∨ (z = b ∧ x = a + 2) := by
  solve_mem hk hp

lemma mem_Sv (hk : t.kind = .Sv) (hp : t.pos = (a, b)) (x z : ℤ) :
    (x, z) ∈ t.cells ↔ (z = b ∧ x = a + 1) ∨
      (z = b + 1 ∧ a ≤ x ∧ x ≤ a + 1) ∨ (z = b + 2 ∧ x = a) := by
  solve_mem hk hp

lemma mem_Zv (hk : t.kind = .Zv) (hp : t.pos = (a, b)) (x z : ℤ) :
    (x, z) ∈ t.cells ↔ (x = a ∧ (z = b ∨ z = b + 1)) ∨
      (x = a + 1 ∧ (z = b + 1 ∨ z = b + 2)) := by
  solve_mem hk hp

end Placed

lemma IsTiling.subset_board (h : IsTiling W H T) {t : Placed}
    (ht : t ∈ T) : t.cells ⊆ board W H := by
  rw [← h.cover]
  exact Finset.subset_biUnion_of_mem Placed.cells ht

lemma IsTiling.boundary_of_mem (h : IsTiling W H T) {t : Placed}
    (ht : t ∈ T) {a b : Cell} (ha : a ∈ t.cells) (hb : b ∉ t.cells) :
    IsBoundary T a b := by
  intro s hs has hbs
  obtain rfl := h.tile_unique hs ht has ha
  exact hb hbs

lemma IsTiling.boundary_of_mem' (h : IsTiling W H T) {t : Placed}
    (ht : t ∈ T) {a b : Cell} (ha : a ∉ t.cells) (hb : b ∈ t.cells) :
    IsBoundary T a b := by
  intro s hs has hbs
  obtain rfl := h.tile_unique hs ht hbs hb
  exact ha has

lemma IsTiling.patA_of_tile (h : IsTiling W H T) {t : Placed}
    (ht : t ∈ T) {l y : ℤ}
    (h0 : (l, y) ∈ t.cells) (h1 : (l + 1, y + 1) ∈ t.cells)
    (n0 : (l - 1, y) ∉ t.cells) (n1 : (l, y + 1) ∉ t.cells) :
    PatA W H T l y := by
  have b0 := h.subset_board ht h0
  have b1 := h.subset_board ht h1
  simp only [board, Finset.mem_product, Finset.mem_Ico] at b0 b1
  unfold PatA
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · exact h.boundary_of_mem' ht n0 h0
  · exact h.boundary_of_mem ht h0 n1
  · exact h.boundary_of_mem' ht n1 h1

lemma IsTiling.patA_of_Sh (h : IsTiling W H T) {t : Placed}
    (ht : t ∈ T) (hk : t.kind = .Sh) :
    PatA W H T t.pos.1 t.pos.2 := by
  apply h.patA_of_tile ht <;>
    simp [Placed.mem_cells, hk, Kind.cells, Prod.ext_iff]

lemma IsTiling.patA_of_Zv (h : IsTiling W H T) {t : Placed}
    (ht : t ∈ T) (hk : t.kind = .Zv) :
    PatA W H T t.pos.1 (t.pos.2 + 1) := by
  apply h.patA_of_tile ht <;>
    simp [Placed.mem_cells, hk, Kind.cells, Prod.ext_iff] <;>
    omega

lemma IsTiling.patA_of_J3 (h : IsTiling W H T) {t : Placed}
    (ht : t ∈ T) (hk : t.kind = .J3) :
    PatA W H T t.pos.1 t.pos.2 := by
  apply h.patA_of_tile ht <;>
    simp [Placed.mem_cells, hk, Kind.cells, Prod.ext_iff]

lemma IsTiling.patA_of_T0 (h : IsTiling W H T) {t : Placed}
    (ht : t ∈ T) (hk : t.kind = .T0) :
    PatA W H T t.pos.1 t.pos.2 := by
  apply h.patA_of_tile ht <;>
    simp [Placed.mem_cells, hk, Kind.cells, Prod.ext_iff]

lemma IsTiling.patA_of_T3 (h : IsTiling W H T) {t : Placed}
    (ht : t ∈ T) (hk : t.kind = .T3) :
    PatA W H T t.pos.1 (t.pos.2 + 1) := by
  apply h.patA_of_tile ht <;>
    simp [Placed.mem_cells, hk, Kind.cells, Prod.ext_iff] <;>
    omega

lemma IsTiling.patB_of_tile (h : IsTiling W H T) {t : Placed}
    (ht : t ∈ T) {l y : ℤ}
    (h0 : (l, y) ∈ t.cells) (h1 : (l, y + 1) ∈ t.cells)
    (n0 : (l - 1, y) ∉ t.cells) (n1 : (l - 1, y + 1) ∉ t.cells) :
    PatB W H T l y := by
  have b0 := h.subset_board ht h0
  have b1 := h.subset_board ht h1
  simp only [board, Finset.mem_product, Finset.mem_Ico] at b0 b1
  exact ⟨by omega, by omega, by omega, by omega,
    h.boundary_of_mem' ht n0 h0, h.boundary_of_mem' ht n1 h1⟩

lemma IsTiling.patB_of_J0 (h : IsTiling W H T) {t : Placed}
    (ht : t ∈ T) (hk : t.kind = .J0) :
    PatB W H T t.pos.1 t.pos.2 := by
  apply h.patB_of_tile ht <;>
    simp [Placed.mem_cells, hk, Kind.cells, Prod.ext_iff]

lemma IsTiling.patB_of_Sv (h : IsTiling W H T) {t : Placed}
    (ht : t ∈ T) (hk : t.kind = .Sv) :
    PatB W H T t.pos.1 (t.pos.2 + 1) := by
  apply h.patB_of_tile ht <;>
    simp [Placed.mem_cells, hk, Kind.cells, Prod.ext_iff] ;
    omega

lemma IsTiling.patD_of_J2 (h : IsTiling W H T) {t : Placed}
    (ht : t ∈ T) (hk : t.kind = .J2) :
    PatD W H T t.pos.1 (t.pos.2 + 2) := by
  have c0 : (t.pos.1, t.pos.2 + 1) ∈ t.cells := by
    simp [Placed.mem_cells, hk, Kind.cells, Prod.ext_iff]
  have c1 : (t.pos.1 + 1, t.pos.2 + 1) ∈ t.cells := by
    simp [Placed.mem_cells, hk, Kind.cells, Prod.ext_iff]
  have c2 : (t.pos.1 + 2, t.pos.2) ∈ t.cells := by
    simp [Placed.mem_cells, hk, Kind.cells, Prod.ext_iff]
  have n0 : (t.pos.1 - 1, t.pos.2 + 1) ∉ t.cells := by
    simp [Placed.mem_cells, hk, Kind.cells, Prod.ext_iff]
  have n1 : (t.pos.1, t.pos.2) ∉ t.cells := by
    simp [Placed.mem_cells, hk, Kind.cells, Prod.ext_iff]
  have n2 : (t.pos.1 + 1, t.pos.2) ∉ t.cells := by
    simp [Placed.mem_cells, hk, Kind.cells, Prod.ext_iff]
  have b0 := h.subset_board ht c0
  have b2 := h.subset_board ht c2
  simp only [board, Finset.mem_product, Finset.mem_Ico] at b0 b2
  have e1 : t.pos.2 + 2 - 1 = t.pos.2 + 1 := by omega
  have e2 : t.pos.2 + 2 - 2 = t.pos.2 := by omega
  unfold PatD
  rw [e1, e2]
  exact ⟨by omega, by omega, by omega, by omega,
    h.boundary_of_mem' ht n0 c0, h.boundary_of_mem' ht n1 c0,
    h.boundary_of_mem' ht n2 c1, h.boundary_of_mem' ht n2 c2⟩

lemma no_patA {r l y : ℤ} (ih : ∀ r' < r, NoPatAt W H T r')
    (hl : l + 1 < r) : ¬ PatA W H T l y := by
  intro p
  have n := (ih (l + 1) hl).1 y
  rw [add_sub_cancel_right] at n
  exact n p

lemma no_patB {r l y : ℤ} (ih : ∀ r' < r, NoPatAt W H T r')
    (hl : l < r) (ho : Odd l) : ¬ PatB W H T l y :=
  fun p => (ih l hl).2.1 ho y p

lemma no_patD {r l y : ℤ} (ih : ∀ r' < r, NoPatAt W H T r')
    (hl : l + 2 < r) (he : Even l) : ¬ PatD W H T l y := by
  intro p
  have n := (ih (l + 2) hl).2.2.2 (he.add even_two) y
  rw [add_sub_cancel_right] at n
  exact n p

/-- 第4節の補題 -/
lemma IsTiling.row_end (h : IsTiling W H T) {r L y : ℤ}
    (ih : ∀ r' < r, NoPatAt W H T r') {t : Placed} (ht : t ∈ T)
    (hL : L ≤ r) (h1 : (L - 1, y) ∈ t.cells) (h2 : (L, y) ∉ t.cells) :
    (t.kind = .Ih ∧ t.pos = (L - 4, y)) ∨
    (t.kind = .J0 ∧ Odd L ∧ (t.pos = (L - 3, y) ∨ t.pos = (L - 1, y - 1))) ∨
    (t.kind = .J2 ∧ Even L ∧ (t.pos = (L - 3, y - 1) ∨ t.pos = (L - 3, y))) ∨
    (t.kind = .Sv ∧ ((Odd L ∧ t.pos = (L - 1, y - 2)) ∨
      (Even L ∧ (t.pos = (L - 2, y - 1) ∨ t.pos = (L - 2, y))))) ∨
    (t.kind = .Zv ∧ L = r ∧ t.pos = (L - 1, y)) := by
  rw [Placed.mem_cells] at h1 h2
  obtain ⟨k, px, py⟩ := t
  cases k <;>
    simp only [Kind.cells, Finset.mem_insert, Finset.mem_singleton,
      Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Int.odd_iff,
      Int.even_iff, reduceCtorEq, false_and, true_and,
      false_or, or_false] at h1 h2 ⊢
  case Ih => omega
  case J0 =>
    have he : Even px := by
      rcases Int.even_or_odd px with he | ho
      · exact he
      · have p : PatB W H T px py := h.patB_of_J0 ht rfl
        exact absurd p (no_patB ih (by omega) ho)
    rw [Int.even_iff] at he
    omega
  case J2 =>
    have ho : Odd px := by
      rcases Int.even_or_odd px with he | ho
      · have p : PatD W H T px (py + 2) := h.patD_of_J2 ht rfl
        exact absurd p (no_patD ih (by omega) he)
      · exact ho
    rw [Int.odd_iff] at ho
    omega
  case Sv =>
    have he : Even px := by
      rcases Int.even_or_odd px with he | ho
      · exact he
      · have p : PatB W H T px (py + 1) := h.patB_of_Sv ht rfl
        exact absurd p (no_patB ih (by omega) ho)
    rw [Int.even_iff] at he
    rcases h1 with h1 | h1 | h1 | h1 <;> omega
  case Sh =>
    have p : PatA W H T px py := h.patA_of_Sh ht rfl
    exact absurd p (no_patA ih (by omega))
  case J3 =>
    have p : PatA W H T px py := h.patA_of_J3 ht rfl
    exact absurd p (no_patA ih (by omega))
  case T0 =>
    have p : PatA W H T px py := h.patA_of_T0 ht rfl
    exact absurd p (no_patA ih (by omega))
  case T3 =>
    have p : PatA W H T px (py + 1) := h.patA_of_T3 ht rfl
    exact absurd p (no_patA ih (by omega))
  case Zv =>
    by_cases hx : px + 1 < r
    · have p : PatA W H T px (py + 1) := h.patA_of_Zv ht rfl
      exact absurd p (no_patA ih hx)
    · omega

/-- 5.4: 右端が r の D はない -/
lemma IsTiling.no_D_at (h : IsTiling W H T) {r : ℤ}
    (ih : ∀ r' < r, NoPatAt W H T r') (hr : Even r) (y : ℤ) :
    ¬ PatD W H T (r - 2) y := by
  rintro ⟨p1, p2, p3, p4, b0, b1, b2, b3⟩
  have hP : (r - 1, y - 2) ∈ board W H := by
    simp only [board, Finset.mem_product, Finset.mem_Ico]; omega
  obtain ⟨t, ht, hc⟩ := h.exists_tile hP
  have n2 : (r - 1, y - 1) ∉ t.cells := by
    have := b2 t ht
    rw [show r - 2 + 1 = r - 1 by omega] at this
    exact this hc
  have n3 : (r, y - 2) ∉ t.cells := by
    have := b3 t ht
    rw [show r - 2 + 1 = r - 1 by omega,
      show r - 2 + 2 = r by omega] at this
    exact this hc
  rcases h.row_end ih ht le_rfl hc n3 with
    ⟨hk, hp⟩ | ⟨-, ho, -⟩ | ⟨hk, -, hp | hp⟩ |
    ⟨hk, ⟨ho, -⟩ | ⟨-, hp | hp⟩⟩ | ⟨hk, -, hp⟩
  · -- Ih → C (l - 2)
    have key := Placed.mem_Ih hk hp
    have b := h.subset_board ht ((key (r - 4) (y - 2)).2 (by omega))
    simp only [board, Finset.mem_product, Finset.mem_Ico] at b
    have q : PatC W H T (r - 4) (y - 2) := by
      refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
      · exact h.boundary_of_mem' ht
          (by rw [key]; omega) (by rw [key]; omega)
      · exact h.boundary_of_mem ht
          (by rw [key]; omega) (by rw [key]; omega)
      · exact h.boundary_of_mem ht
          (by rw [key]; omega) (by rw [key]; omega)
      · rw [show r - 4 + 1 = r - 2 - 1 by omega,
          show r - 4 + 2 = r - 2 by omega,
          show y - 2 + 1 = y - 1 by omega]
        exact b0
    have n := (ih (r - 2) (by omega)).2.2.1 (hr.sub even_two) (y - 2)
    rw [show r - 2 - 2 = r - 4 by omega] at n
    exact n q
  · -- J0
    exact absurd hr (Int.not_even_iff_odd.mpr ho)
  · -- J2 上段 → A (l - 1)
    have key := Placed.mem_J2 hk hp
    have b := h.subset_board ht ((key (r - 3) (y - 2)).2 (by omega))
    simp only [board, Finset.mem_product, Finset.mem_Ico] at b
    have q : PatA W H T (r - 3) (y - 2) := by
      refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
      · exact h.boundary_of_mem' ht
          (by rw [key]; omega) (by rw [key]; omega)
      · exact h.boundary_of_mem ht
          (by rw [key]; omega) (by rw [key]; omega)
      · rw [show r - 3 + 1 = r - 2 by omega,
          show r - 3 = r - 2 - 1 by omega,
          show y - 2 + 1 = y - 1 by omega]
        exact b0
    exact absurd q (no_patA ih (by omega))
  · -- J2 下段: 辺をまたぐ
    have key := Placed.mem_J2 hk hp
    exact absurd ((key (r - 1) (y - 1)).2 (by omega)) n2
  · -- Sv 上段
    exact absurd hr (Int.not_even_iff_odd.mpr ho)
  · -- Sv 中段: 辺をまたぐ
    have key := Placed.mem_Sv hk hp
    exact absurd ((key (r - 2) (y - 1)).2 (by omega))
      (b1 t ht ((key (r - 2) (y - 2)).2 (by omega)))
  · -- Sv 下段: 辺をまたぐ
    have key := Placed.mem_Sv hk hp
    exact absurd ((key (r - 1) (y - 1)).2 (by omega)) n2
  · -- Zv 下段: 辺をまたぐ
    have key := Placed.mem_Zv hk hp
    exact absurd ((key (r - 1) (y - 1)).2 (by omega)) n2

/-- 5.3: 右端が r の C はない -/
lemma IsTiling.no_C_at (h : IsTiling W H T) {r : ℤ}
    (ih : ∀ r' < r, NoPatAt W H T r')
    (hA : ∀ y, ¬ PatA W H T (r - 1) y) (hr : Even r) (y : ℤ) :
    ¬ PatC W H T (r - 2) y := by
  rintro ⟨p1, p2, p3, p4, b0, b1, b2, b3⟩
  have hP : (r - 1, y + 1) ∈ board W H := by
    simp only [board, Finset.mem_product, Finset.mem_Ico]; omega
  obtain ⟨t, ht, hc⟩ := h.exists_tile hP
  have n2 : (r - 1, y) ∉ t.cells := by
    intro hm
    have := b2 t ht
    rw [show r - 2 + 1 = r - 1 by omega] at this
    exact this hm hc
  have n3 : (r, y + 1) ∉ t.cells := by
    have := b3 t ht
    rw [show r - 2 + 1 = r - 1 by omega,
      show r - 2 + 2 = r by omega] at this
    exact this hc
  -- J2 下段と Sv 下段で共通の A (r - 2)
  have mkA : (r - 2, y + 1) ∉ t.cells → False := by
    intro n4
    have q : PatA W H T (r - 2) y := by
      refine ⟨by omega, by omega, by omega, by omega, b0, b1, ?_⟩
      rw [show r - 2 + 1 = r - 1 by omega]
      exact h.boundary_of_mem' ht n4 hc
    exact no_patA ih (by omega) q
  rcases h.row_end ih ht le_rfl hc n3 with
    ⟨hk, hp⟩ | ⟨-, ho, -⟩ | ⟨hk, -, hp | hp⟩ |
    ⟨hk, ⟨ho, -⟩ | ⟨-, hp | hp⟩⟩ | ⟨hk, -, hp⟩
  · -- Ih → D (l - 2)
    have key := Placed.mem_Ih hk hp
    have b := h.subset_board ht ((key (r - 4) (y + 1)).2 (by omega))
    simp only [board, Finset.mem_product, Finset.mem_Ico] at b
    have q : PatD W H T (r - 4) (y + 2) := by
      refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
      · exact h.boundary_of_mem' ht
          (by rw [key]; omega) (by rw [key]; omega)
      · exact h.boundary_of_mem' ht
          (by rw [key]; omega) (by rw [key]; omega)
      · exact h.boundary_of_mem' ht
          (by rw [key]; omega) (by rw [key]; omega)
      · rw [show y + 2 - 2 = y by omega,
          show r - 4 + 1 = r - 2 - 1 by omega,
          show r - 4 + 2 = r - 2 by omega]
        exact b0
    have he : Even (r - 4) := by
      rw [Int.even_iff] at hr ⊢; omega
    exact no_patD ih (by omega) he q
  · -- J0
    exact absurd hr (Int.not_even_iff_odd.mpr ho)
  · -- J2 上段: 辺をまたぐ
    have key := Placed.mem_J2 hk hp
    exact n2 ((key (r - 1) y).2 (by omega))
  · -- J2 下段 → A
    have key := Placed.mem_J2 hk hp
    exact mkA (by rw [key]; omega)
  · -- Sv 上段
    exact absurd hr (Int.not_even_iff_odd.mpr ho)
  · -- Sv 中段: 辺をまたぐ
    have key := Placed.mem_Sv hk hp
    exact n2 ((key (r - 1) y).2 (by omega))
  · -- Sv 下段 → A
    have key := Placed.mem_Sv hk hp
    exact mkA (by rw [key]; omega)
  · -- Zv 下段 → 右端 r の A
    have q := h.patA_of_Zv ht hk
    rw [hp] at q
    exact hA _ q

/-- 5.1 の 1 ステップ: y+2 に A がなければ y にもない -/
lemma IsTiling.no_A_step (h : IsTiling W H T) {r y : ℤ}
    (ih : ∀ r' < r, NoPatAt W H T r')
    (higher : ¬ PatA W H T (r - 1) (y + 2)) :
    ¬ PatA W H T (r - 1) y := by
  rintro ⟨p1, p2, p3, p4, b0, b1, b2⟩
  have hP : (r - 1, y + 1) ∈ board W H := by
    simp only [board, Finset.mem_product, Finset.mem_Ico]; omega
  obtain ⟨t, ht, hc⟩ := h.exists_tile hP
  have n2 : (r - 1, y) ∉ t.cells :=
    fun hm => b1 t ht hm hc
  have n3 : (r, y + 1) ∉ t.cells := by
    have := b2 t ht
    rw [show r - 1 + 1 = r by omega] at this
    exact this hc
  -- J2 下段と Sv 下段で共通の B (r - 1)
  have mkB : (r - 2, y + 1) ∉ t.cells → Even r → False := by
    intro n4 he
    have q : PatB W H T (r - 1) y := by
      refine ⟨by omega, by omega, by omega, by omega, b0, ?_⟩
      rw [show r - 1 - 1 = r - 2 by omega]
      exact h.boundary_of_mem' ht n4 hc
    have ho : Odd (r - 1) := by
      rw [Int.even_iff] at he; rw [Int.odd_iff]; omega
    exact no_patB ih (by omega) ho q
  rcases h.row_end ih ht le_rfl hc n3 with
    ⟨hk, hp⟩ | ⟨hk, ho, hp | hp⟩ | ⟨hk, he, hp | hp⟩ |
    ⟨hk, ⟨-, hp⟩ | ⟨he, hp | hp⟩⟩ | ⟨hk, -, hp⟩
  · -- Ih: 左のマス Q = (r-2, y) へ
    have key := Placed.mem_Ih hk hp
    have b := h.subset_board ht ((key (r - 4) (y + 1)).2 (by omega))
    simp only [board, Finset.mem_product, Finset.mem_Ico] at b
    have hQ : (r - 2, y) ∈ board W H := by
      simp only [board, Finset.mem_product, Finset.mem_Ico]; omega
    obtain ⟨s, hs, hQc⟩ := h.exists_tile hQ
    have m0 : (r - 1, y) ∉ s.cells := by
      have := b0 s hs
      rw [show r - 1 - 1 = r - 2 by omega] at this
      exact this hQc
    have m1 : ∀ x, r - 4 ≤ x → x ≤ r - 1 → (x, y + 1) ∉ s.cells := by
      intro x x1 x2 hm
      have e := h.tile_unique hs ht hm ((key x (y + 1)).2 (by omega))
      rw [e, key] at hQc
      omega
    have m2 : (r - 1 - 1, y) ∈ s.cells := by
      rw [show r - 1 - 1 = r - 2 by omega]; exact hQc
    -- J0 上段と Sv 上段で共通の D (r - 4)
    have mkD : (r - 3, y) ∉ s.cells → Odd (r - 1) → False := by
      intro n4 ho
      have q : PatD W H T (r - 4) (y + 2) := by
        refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
        · exact h.boundary_of_mem' ht
            (by rw [key]; omega) (by rw [key]; omega)
        · exact h.boundary_of_mem' ht
            (by rw [key]; omega) (by rw [key]; omega)
        · exact h.boundary_of_mem' ht
            (by rw [key]; omega) (by rw [key]; omega)
        · rw [show y + 2 - 2 = y by omega,
            show r - 4 + 1 = r - 3 by omega,
            show r - 4 + 2 = r - 2 by omega]
          exact h.boundary_of_mem' hs n4 hQc
      have he : Even (r - 4) := by
        rw [Int.odd_iff] at ho; rw [Int.even_iff]; omega
      exact no_patD ih (by omega) he q
    rcases h.row_end ih hs (L := r - 1) (by omega) m2 m0 with
      ⟨sk, sp⟩ | ⟨sk, so, sp | sp⟩ | ⟨sk, se, sp | sp⟩ |
      ⟨sk, ⟨so, sp⟩ | ⟨-, sp | sp⟩⟩ | ⟨-, sr, -⟩
    · -- Ih → A (r - 4)
      have skey := Placed.mem_Ih sk sp
      have c := h.subset_board hs ((skey (r - 5) y).2 (by omega))
      simp only [board, Finset.mem_product, Finset.mem_Ico] at c
      have q : PatA W H T (r - 5) y := by
        refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
        · exact h.boundary_of_mem' hs
            (by rw [skey]; omega) (by rw [skey]; omega)
        · exact h.boundary_of_mem hs
            (by rw [skey]; omega) (by rw [skey]; omega)
        · exact h.boundary_of_mem' ht
            (by rw [key]; omega) (by rw [key]; omega)
      exact no_patA ih (by omega) q
    · -- J0 下段: 重なる
      exact m1 (r - 4) (by omega) (by omega)
        (Placed.mem_cells.2 (by
          rw [sk, sp]; simp [Kind.cells, Prod.ext_iff] ; omega))
    · -- J0 上段 → D
      have skey := Placed.mem_J0 sk sp
      exact mkD (by rw [skey]; omega) so
    · -- J2 上段 → B (r - 4)
      have skey := Placed.mem_J2 sk sp
      have c := h.subset_board hs ((skey (r - 4) y).2 (by omega))
      simp only [board, Finset.mem_product, Finset.mem_Ico] at c
      have q : PatB W H T (r - 4) y := by
        refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
        · exact h.boundary_of_mem' hs
            (by rw [skey]; omega) (by rw [skey]; omega)
        · exact h.boundary_of_mem' ht
            (by rw [key]; omega) (by rw [key]; omega)
      have ho : Odd (r - 4) := by
        rw [Int.even_iff] at se; rw [Int.odd_iff]; omega
      exact no_patB ih (by omega) ho q
    · -- J2 下段: 重なる
      exact m1 (r - 4) (by omega) (by omega)
        (Placed.mem_cells.2 (by
          rw [sk, sp]; simp [Kind.cells, Prod.ext_iff] ; omega))
    · -- Sv 上段 → D
      have skey := Placed.mem_Sv sk sp
      exact mkD (by rw [skey]; omega) so
    · -- Sv 中段: 重なる
      exact m1 (r - 3) (by omega) (by omega)
        (Placed.mem_cells.2 (by
          rw [sk, sp]; simp [Kind.cells, Prod.ext_iff] ; omega))
    · -- Sv 下段: 重なる
      exact m1 (r - 3) (by omega) (by omega)
        (Placed.mem_cells.2 (by
          rw [sk, sp]; simp [Kind.cells, Prod.ext_iff] ; omega))
    · -- Zv 下段: L = r でないので不可
      exact absurd sr (by omega)
  · -- J0 下段 → D (r - 3)
    have key := Placed.mem_J0 hk hp
    have b := h.subset_board ht ((key (r - 3) (y + 1)).2 (by omega))
    simp only [board, Finset.mem_product, Finset.mem_Ico] at b
    have q : PatD W H T (r - 3) (y + 2) := by
      refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
      · exact h.boundary_of_mem' ht
          (by rw [key]; omega) (by rw [key]; omega)
      · exact h.boundary_of_mem' ht
          (by rw [key]; omega) (by rw [key]; omega)
      · exact h.boundary_of_mem' ht
          (by rw [key]; omega) (by rw [key]; omega)
      · rw [show y + 2 - 2 = y by omega,
          show r - 3 + 1 = r - 1 - 1 by omega,
          show r - 3 + 2 = r - 1 by omega]
        exact b0
    have he : Even (r - 3) := by
      rw [Int.odd_iff] at ho; rw [Int.even_iff]; omega
    exact no_patD ih (by omega) he q
  · -- J0 上段: 辺をまたぐ
    exact n2 (Placed.mem_cells.2 (by
      rw [hk, hp]; simp [Kind.cells, Prod.ext_iff]))
  · -- J2 上段: 辺をまたぐ
    exact n2 (Placed.mem_cells.2 (by
      rw [hk, hp]; simp [Kind.cells, Prod.ext_iff]))
  · -- J2 下段 → B
    have key := Placed.mem_J2 hk hp
    exact mkB (by rw [key]; omega) he
  · -- Sv 上段: 辺をまたぐ
    exact n2 (Placed.mem_cells.2 (by
      rw [hk, hp]; simp [Kind.cells, Prod.ext_iff] ; omega))
  · -- Sv 中段: 辺をまたぐ
    exact n2 (Placed.mem_cells.2 (by
      rw [hk, hp]; simp [Kind.cells, Prod.ext_iff]))
  · -- Sv 下段 → B
    have key := Placed.mem_Sv hk hp
    exact mkB (by rw [key]; omega) he
  · -- Zv 下段 → より上の A
    have q := h.patA_of_Zv ht hk
    rw [hp] at q
    rw [show y + 2 = y + 1 + 1 by omega] at higher
    exact higher q

/-- 5.1: 右端が r の A はない -/
lemma IsTiling.no_A_at (h : IsTiling W H T) {r : ℤ}
    (ih : ∀ r' < r, NoPatAt W H T r') :
    ∀ y, ¬ PatA W H T (r - 1) y := by
  have aux : ∀ n : ℕ, ∀ y : ℤ, (H : ℤ) - y ≤ n →
      ¬ PatA W H T (r - 1) y := by
    intro n
    induction n with
    | zero =>
      intro y hn p
      have := p.2.2.2.1
      omega
    | succ n ihn =>
      intro y hn
      exact h.no_A_step ih (ihn (y + 2) (by omega))
  exact fun y => aux ((H : ℤ) - y).toNat y (by omega)

/-- a が s にあって t にないなら、t のマスは s にない -/
lemma IsTiling.not_mem_of_ne (h : IsTiling W H T) {s t : Placed}
    (hs : s ∈ T) (ht : t ∈ T) {a c : Cell}
    (ha : a ∈ s.cells) (na : a ∉ t.cells) (hc : c ∈ t.cells) :
    c ∉ s.cells := by
  intro hcs
  rw [h.tile_unique hs ht hcs hc] at ha
  exact na ha

/-- 5.2: 右端が r の B はない -/
lemma IsTiling.no_B_at (h : IsTiling W H T) {r : ℤ}
    (ih : ∀ r' < r, NoPatAt W H T r')
    (hA : ∀ y, ¬ PatA W H T (r - 1) y) (hr : Odd r) (y : ℤ) :
    ¬ PatB W H T r y := by
  rintro ⟨p1, p2, p3, p4, b0, b1⟩
  have hr' : r % 2 = 1 := Int.odd_iff.mp hr
  have hP : (r - 1, y) ∈ board W H := by
    simp only [board, Finset.mem_product, Finset.mem_Ico]; omega
  obtain ⟨t, ht, hc⟩ := h.exists_tile hP
  have n3 : (r, y) ∉ t.cells := b0 t ht hc
  -- J0 上段と Sv 上段で共通の A (r - 1)
  have mkA : (r - 2, y) ∉ t.cells → (r - 1, y + 1) ∉ t.cells → False := by
    intro n4 n5
    have q : PatA W H T (r - 1) y := by
      refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
      · rw [show r - 1 - 1 = r - 2 by omega]
        exact h.boundary_of_mem' ht n4 hc
      · exact h.boundary_of_mem ht hc n5
      · rw [show r - 1 + 1 = r by omega]
        exact b1
    exact hA y q
  rcases h.row_end ih ht le_rfl hc n3 with
    ⟨hk, hp⟩ | ⟨hk, -, hp | hp⟩ | ⟨-, he, -⟩ |
    ⟨hk, ⟨-, hp⟩ | ⟨he, -⟩⟩ | ⟨hk, -, hp⟩
  · -- Ih
    have key := Placed.mem_Ih hk hp
    have b := h.subset_board ht ((key (r - 4) y).2 (by omega))
    simp only [board, Finset.mem_product, Finset.mem_Ico] at b
    have hQ : (r - 1, y + 1) ∈ board W H := by
      simp only [board, Finset.mem_product, Finset.mem_Ico]; omega
    obtain ⟨s, hs, hQc⟩ := h.exists_tile hQ
    have m0 : (r, y + 1) ∉ s.cells := b1 s hs hQc
    have nt : (r - 1, y + 1) ∉ t.cells := by rw [key]; omega
    rcases h.row_end ih hs le_rfl hQc m0 with
      ⟨sk, sp⟩ | ⟨sk, -, sp | sp⟩ | ⟨-, se, -⟩ |
      ⟨sk, ⟨-, sp⟩ | ⟨se, -⟩⟩ | ⟨sk, -, sp⟩
    · -- Ih → B (r - 4)
      have skey := Placed.mem_Ih sk sp
      have q : PatB W H T (r - 4) y := by
        refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
        · exact h.boundary_of_mem' ht
            (by rw [key]; omega) (by rw [key]; omega)
        · exact h.boundary_of_mem' hs
            (by rw [skey]; omega) (by rw [skey]; omega)
      have ho : Odd (r - 4) := by
        rw [Int.odd_iff] at hr ⊢; omega
      exact no_patB ih (by omega) ho q
    · -- J0 下段 → A (r - 4)
      have skey := Placed.mem_J0 sk sp
      have q : PatA W H T (r - 4) y := by
        refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
        · exact h.boundary_of_mem' ht
            (by rw [key]; omega) (by rw [key]; omega)
        · exact h.boundary_of_mem ht
            (by rw [key]; omega) (by rw [key]; omega)
        · exact h.boundary_of_mem' hs
            (by rw [skey]; omega) (by rw [skey]; omega)
      exact no_patA ih (by omega) q
    · -- J0 上段: 重なる
      exact h.not_mem_of_ne hs ht hQc nt hc
        (Placed.mem_cells.2 (by
          rw [sk, sp]; simp [Kind.cells, Prod.ext_iff]))
    · -- J2
      exact absurd se (Int.not_even_iff_odd.mpr hr)
    · -- Sv 上段: 重なる
      exact h.not_mem_of_ne hs ht hQc nt hc
        (Placed.mem_cells.2 (by
          rw [sk, sp]; simp [Kind.cells, Prod.ext_iff] ; omega))
    · -- Sv 中段・下段
      exact absurd se (Int.not_even_iff_odd.mpr hr)
    · -- Zv 下段 → 右端 r の A
      have q := h.patA_of_Zv hs sk
      rw [sp] at q
      exact hA _ q
  · -- J0 下段
    have key := Placed.mem_J0 hk hp
    have b := h.subset_board ht ((key (r - 3) (y + 1)).2 (by omega))
    simp only [board, Finset.mem_product, Finset.mem_Ico] at b
    have hQ : (r - 1, y + 1) ∈ board W H := by
      simp only [board, Finset.mem_product, Finset.mem_Ico]; omega
    obtain ⟨s, hs, hQc⟩ := h.exists_tile hQ
    have m0 : (r, y + 1) ∉ s.cells := b1 s hs hQc
    have nt : (r - 1, y + 1) ∉ t.cells := by rw [key]; omega
    have c3 : (r - 3, y + 1) ∈ t.cells := by rw [key]; omega
    rcases h.row_end ih hs le_rfl hQc m0 with
      ⟨sk, sp⟩ | ⟨sk, -, sp | sp⟩ | ⟨-, se, -⟩ |
      ⟨sk, ⟨-, sp⟩ | ⟨se, -⟩⟩ | ⟨sk, -, sp⟩
    · -- Ih: 重なる
      exact h.not_mem_of_ne hs ht hQc nt c3
        (Placed.mem_cells.2 (by
          rw [sk, sp]; simp [Kind.cells, Prod.ext_iff]))
    · -- J0 下段: 重なる
      exact h.not_mem_of_ne hs ht hQc nt c3
        (Placed.mem_cells.2 (by
          rw [sk, sp]; simp [Kind.cells, Prod.ext_iff]))
    · -- J0 上段: 重なる
      exact h.not_mem_of_ne hs ht hQc nt hc
        (Placed.mem_cells.2 (by
          rw [sk, sp]; simp [Kind.cells, Prod.ext_iff]))
    · exact absurd se (Int.not_even_iff_odd.mpr hr)
    · -- Sv 上段: 重なる
      exact h.not_mem_of_ne hs ht hQc nt hc
        (Placed.mem_cells.2 (by
          rw [sk, sp]; simp [Kind.cells, Prod.ext_iff] ; omega))
    · exact absurd se (Int.not_even_iff_odd.mpr hr)
    · -- Zv 下段 → 右端 r の A
      have q := h.patA_of_Zv hs sk
      rw [sp] at q
      exact hA _ q
  · -- J0 上段 → A (r - 1)
    have key := Placed.mem_J0 hk hp
    exact mkA (by rw [key]; omega) (by rw [key]; omega)
  · -- J2
    exact absurd he (Int.not_even_iff_odd.mpr hr)
  · -- Sv 上段 → A (r - 1)
    have key := Placed.mem_Sv hk hp
    exact mkA (by rw [key]; omega) (by rw [key]; omega)
  · exact absurd he (Int.not_even_iff_odd.mpr hr)
  · -- Zv 下段: 辺をまたぐ
    exact b1 t ht
      (Placed.mem_cells.2 (by
        rw [hk, hp]; simp [Kind.cells, Prod.ext_iff]))
      (show (r, y + 1) ∈ t.cells from Placed.mem_cells.2 (by
        rw [hk, hp]; simp [Kind.cells, Prod.ext_iff]))

lemma noPatAt (h : IsTiling W H T) (r : ℕ) : NoPatAt W H T r := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    have ih' : ∀ r' < (r : ℤ), NoPatAt W H T r' := by
      intro r' hr'
      rcases lt_or_ge r' 0 with hn | h0
      · refine ⟨fun y p => ?_, fun _ y p => ?_,
          fun _ y p => ?_, fun _ y p => ?_⟩ <;>
          exact absurd p.1 (by omega)
      · lift r' to ℕ using h0
        exact ih r' (by omega)
    have hA : ∀ y, ¬ PatA W H T ((r : ℤ) - 1) y :=
      h.no_A_at ih'
    refine ⟨hA, ?_, ?_, ?_⟩
    · exact fun hr y => h.no_B_at ih' hA hr y
    · exact fun hr y => h.no_C_at ih' hA hr y
    · exact fun hr y => h.no_D_at ih' hr y

lemma noPatAt_int (h : IsTiling W H T) {r : ℤ} (hr : 0 ≤ r) :
    NoPatAt W H T r := by
  lift r to ℕ using hr
  exact noPatAt h r

lemma IsTiling.not_patA (h : IsTiling W H T) (l y : ℤ) :
    ¬ PatA W H T l y := by
  intro p
  have hl : 0 ≤ l := p.1
  have n := (noPatAt_int h (r := l + 1) (by omega)).1 y
  rw [add_sub_cancel_right] at n
  exact n p

lemma IsTiling.not_patB (h : IsTiling W H T) {l y : ℤ} (hl : Odd l) :
    ¬ PatB W H T l y :=
  fun p => (noPatAt_int h p.1).2.1 hl y p

lemma IsTiling.not_patD (h : IsTiling W H T) {l y : ℤ} (hl : Even l) :
    ¬ PatD W H T l y := by
  intro p
  have hl0 : 0 ≤ l := p.1
  have n := (noPatAt_int h (r := l + 2) (by omega)).2.2.2
    (hl.add even_two) y
  rw [add_sub_cancel_right] at n
  exact n p

theorem main (h : IsTiling W H T) :
    ∀ t ∈ T, t.kind = .Ih ∨
      ((t.kind = .J0 ∨ t.kind = .Sv) ∧ Even t.pos.1) ∨
      (t.kind = .J2 ∧ Odd t.pos.1) := by
  intro t ht
  cases hk : t.kind
  case Ih => simp
  case J0 =>
    rcases Int.even_or_odd t.pos.1 with he | ho
    · simp [he]
    · exact absurd (h.patB_of_J0 ht hk) (h.not_patB ho)
  case Sv =>
    rcases Int.even_or_odd t.pos.1 with he | ho
    · simp [he]
    · exact absurd (h.patB_of_Sv ht hk) (h.not_patB ho)
  case J2 =>
    rcases Int.even_or_odd t.pos.1 with he | ho
    · exact absurd (h.patD_of_J2 ht hk) (h.not_patD he)
    · simp [ho]
  case Sh => exact absurd (h.patA_of_Sh ht hk) (h.not_patA _ _)
  case Zv => exact absurd (h.patA_of_Zv ht hk) (h.not_patA _ _)
  case J3 => exact absurd (h.patA_of_J3 ht hk) (h.not_patA _ _)
  case T0 => exact absurd (h.patA_of_T0 ht hk) (h.not_patA _ _)
  case T3 => exact absurd (h.patA_of_T3 ht hk) (h.not_patA _ _)

example : IsTiling 4 1 {⟨.Ih, (0, 0)⟩} :=
  ⟨by simp, by decide⟩

theorem even_width (h : IsTiling W H T) (hH : 2 ≤ H) :
    Even (W : ℤ) := by
  rcases Int.even_or_odd (W : ℤ) with he | ho
  · exact he
  · exfalso
    apply h.not_patB (l := W) (y := 0) ho
    refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
    all_goals
      intro t ht _ hb
      have := h.subset_board ht hb
      simp only [board, Finset.mem_product, Finset.mem_Ico] at this
      omega
