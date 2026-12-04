module

public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Count

set_option linter.style.header false

/-! Finite counting arguments for the joint stability classification. -/

@[expose] public section

namespace ZeroOneCRNT.StabilityCeilingCounts

/-- The order is `(r, s)`: regular positive equilibria and all positive attractors. -/
def admitted (r s : ℕ) : Prop :=
  (r = 0 ∧ s ≤ 1) ∨ (r = 1 ∧ s ≤ 1) ∨ (r = 2 ∧ (s = 1 ∨ s = 2)) ∨
    (r = 3 ∧ (s = 1 ∨ s = 2)) ∨ (r = 4 ∧ s = 2) ∨ (r = 5 ∧ s = 3)

/-- The row of the table for a field with only regular positive equilibria. -/
def admittedAllRegular (r s : ℕ) : Prop :=
  (r = 0 ∧ s = 0) ∨ (r = 1 ∧ s ≤ 1) ∨ (r = 2 ∧ s = 1) ∨
    (r = 3 ∧ (s = 1 ∨ s = 2)) ∨ (r = 4 ∧ s = 2) ∨ (r = 5 ∧ s = 3)

/-- A root is recorded by the signs on its two sides. A true sign means
the field is positive on that side. -/
def crossingDirections (roots : List (Bool × Bool)) : List Bool :=
  (roots.filter fun root => decide (root.1 ≠ root.2)).map Prod.fst

private theorem change_head {a b : Bool × Bool} (h : a.2 = b.2)
    (xs : List (Bool × Bool)) :
    (a :: xs).IsChain (fun r s => r.2 = s.1) ↔ (b :: xs).IsChain (fun r s => r.2 = s.1) := by
  cases xs with
  | nil => simp
  | cons c cs => simp only [List.isChain_cons_cons, h]

private theorem filter_crossings_chain (previous : Bool × Bool) (roots : List (Bool × Bool))
    (h : (previous :: roots).IsChain (fun r s => r.2 = s.1)) :
    (previous :: roots.filter fun r => decide (r.1 ≠ r.2)).IsChain (fun r s => r.2 = s.1) := by
  induction roots generalizing previous with
  | nil => simp
  | cons a as ih =>
    obtain ⟨hprev, ht⟩ := List.isChain_cons_cons.mp h
    have hi := ih a ht
    by_cases ha : a.1 = a.2
    · simpa [ha] using (change_head (hprev.trans ha) _).mpr hi
    · simpa [ha, List.isChain_cons_cons, hprev] using hi

/-- Removing even-order zeros preserves the alternation of the remaining crossings. -/
theorem crossingDirections_alternate (roots : List (Bool × Bool))
    (h : roots.IsChain (fun r s => r.2 = s.1)) :
    (crossingDirections roots).IsChain (· ≠ ·) := by
  cases roots with
  | nil => simp [crossingDirections]
  | cons a as =>
    have hprev : ((a.1, a.1) :: a :: as).IsChain (fun r s => r.2 = s.1) :=
      List.isChain_cons_cons.mpr ⟨rfl, h⟩
    have hf := (filter_crossings_chain (a.1, a.1) (a :: as) hprev).tail
    rw [crossingDirections, List.isChain_map]
    apply hf.imp_of_mem_imp
    intro r s hr _ hrs
    have hrne : r.1 ≠ r.2 := of_decide_eq_true (List.mem_filter.mp hr).2
    exact fun hEq => hrne (hEq.trans hrs.symm)

/-- The root list contains sign-changing zeros only. `true` denotes a downward
crossing and `false` an upward crossing. -/
theorem alternating_count_balance : ∀ (crossings : List Bool),
    crossings.IsChain (· ≠ ·) →
      crossings.count true ≤ crossings.count false + 1 ∧
      crossings.count false ≤ crossings.count true + 1
  | [], _ => by simp
  | [b], _ => by cases b <;> decide
  | b₁ :: b₂ :: rest, h => by
    obtain ⟨h₁₂, ht⟩ := List.isChain_cons_cons.mp h
    have hi := alternating_count_balance rest ht.tail
    cases b₁ <;> cases b₂ <;> simp_all

/-- Finite counting on the graph. Every regular zero is a crossing of weight one.
Every singular crossing has weight at least three. `up ≤ 2 + singular` follows
from the upper bound of two upward regular crossings. -/
theorem graph_counts_in_table {r s singular up : ℕ}
    (hcount : r + singular = s + up) (hweight : r + 3 * singular ≤ 5)
    (hdown : s ≤ up + 1) (hup : up ≤ s + 1) (hupCap : up ≤ 2 + singular) :
    admitted r s ∧ (singular = 0 → admittedAllRegular r s) := by
  unfold admitted admittedAllRegular
  omega

/-- Each exceptional fiber contains at most one regular attractor and at most
one regular nonattractor. Singular equilibria in these fibers contribute zero
to both counts. The split-fiber sign lemma supplies `hsplit`. -/
theorem exceptional_counts_in_all_regular_table {d₁ d₂ u₁ u₂ : ℕ}
    (hd₁ : d₁ ≤ 1) (hd₂ : d₂ ≤ 1) (hu₁ : u₁ ≤ 1) (hu₂ : u₂ ≤ 1)
    (hsplit : d₁ + u₁ = 1 → d₂ + u₂ = 1 → d₁ + d₂ = 1) :
    admittedAllRegular (d₁ + d₂ + u₁ + u₂) (d₁ + d₂) := by
  unfold admittedAllRegular
  omega

theorem admitted_of_all_regular {r s : ℕ} (h : admittedAllRegular r s) : admitted r s := by
  unfold admitted admittedAllRegular at *
  omega

/-- A regular full graph with positive initial residual has at least as many
downward as upward crossings. A positive final residual makes the counts equal. -/
theorem dense_crossing_caps {down up : ℕ} (htotal : down + up ≤ 5)
    (hbalance : up ≤ down ∧ down ≤ up + 1) :
    down ≤ 3 ∧ up ≤ 2 ∧ (down = up → down ≤ 2) := by omega

/-- The same counting inequality applies after regularizing in a fixed support.
In particular a three-root bound gives the zero- and one-cross-term ceiling. -/
theorem stable_cap_of_regular_root_cap {s down up cap : ℕ}
    (hpersist : s ≤ down) (hbalance : down ≤ up + 1) (hcap : down + up ≤ cap) :
    2 * s ≤ cap + 1 := by omega

theorem regular_count_ge_twice_stable_sub_one {r s : ℕ} (h : admittedAllRegular r s) :
    2 * s ≤ r + 1 := by
  unfold admittedAllRegular at h
  omega

end ZeroOneCRNT.StabilityCeilingCounts
