/-
Check21: the covers of the main rows are covers, whatever the choices (C21-R9 in the form the
checker uses: the blocks are built by a construction that is correct by itself, so no table has
to be verified).
-/
import Mathlib
import QEDVerify.Check21Def

namespace QEDVerify.Check21

open QEDVerify.Check29

theorem mem_grp {g : ℕ} (hg : 0 < g) {xs : List ℕ} {i : ℕ} (hi : i < xs.length) :
    xs[i] ∈ grp g xs (i / g) := by
  unfold grp
  have h1 : g * (i / g) ≤ i := Nat.mul_div_le i g
  have h2 : i - g * (i / g) < g := by
    have := Nat.mod_lt i hg
    rw [Nat.mod_def] at this
    exact this
  have hlen : i - g * (i / g) < (xs.drop (g * (i / g))).length := by
    rw [List.length_drop]
    omega
  have hlen2 : i - g * (i / g) < ((xs.drop (g * (i / g))).take g).length := by
    rw [List.length_take]
    exact Nat.lt_min.2 ⟨h2, hlen⟩
  have h3 : ((xs.drop (g * (i / g))).take g)[i - g * (i / g)] = xs[i] := by
    rw [List.getElem_take, List.getElem_drop]
    congr 1
    omega
  rw [← h3]
  exact List.getElem_mem hlen2

theorem div_lt_ceil {g idx len : ℕ} (hg : 0 < g) (h : idx < len) :
    idx / g < (len + g - 1) / g := by
  have h1 : idx / g * g ≤ idx := Nat.div_mul_le_self idx g
  have h2 : (idx / g + 1) * g ≤ len + g - 1 := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have h3 := (Nat.le_div_iff_mul_le hg).2 h2
  omega

theorem mkSegs_cover (top b : ℕ) : ∀ (segs : List (ℕ × ℕ)) (lo s : ℕ), lo ≤ s → s ≤ top →
    ∃ sg ∈ mkSegs top b lo segs, sg.1 ≤ s ∧ s ≤ sg.2.1 := by
  intro segs
  induction segs with
  | nil =>
    intro lo s h1 h2
    refine ⟨(lo, top, b), ?_, h1, h2⟩
    show (lo, top, b) ∈ (if lo ≤ top then [(lo, top, b)] else [])
    rw [if_pos (by omega)]
    exact List.mem_singleton.2 rfl
  | cons hb rest ih =>
    intro lo s h1 h2
    obtain ⟨hi, b1⟩ := hb
    have hdef : mkSegs top b lo ((hi, b1) :: rest) =
        if lo ≤ top then (lo, max lo (min hi top), b1) :: mkSegs top b (max lo (min hi top) + 1) rest
        else [] := rfl
    rw [hdef, if_pos (by omega)]
    by_cases hs : s ≤ max lo (min hi top)
    · exact ⟨_, List.mem_cons_self, h1, hs⟩
    · obtain ⟨sg, hsg, h3⟩ := ih (max lo (min hi top) + 1) s (by omega) h2
      exact ⟨sg, List.mem_cons_of_mem _ hsg, h3⟩

/-- **The cover.**  Every set of at most `t` elements of `xs` lies in one of the blocks. -/
theorem cov_sound (ch : ℕ → ℕ → ℕ → Choice) :
    ∀ (fuel : ℕ) (xs : List ℕ) (t b : ℕ) (S : Finset ℕ), (∀ x ∈ S, x ∈ xs) → S.card ≤ t →
      ∃ B ∈ cov ch fuel xs t b, ∀ x ∈ S, x ∈ B := by
  intro fuel
  induction fuel with
  | zero =>
    intro xs t b S hS _
    exact ⟨xs, List.mem_singleton.2 rfl, hS⟩
  | succ fuel ih =>
    intro xs t b S hS hcard
    have hdef : cov ch (fuel + 1) xs t b =
        if xs.length ≤ b then [xs]
        else if t == 0 then [[]]
        else
          match ch xs.length t b with
          | .whole => [xs]
          | .split a segs =>
            if 0 < a ∧ a < xs.length then
              (mkSegs (min t a) b 0 segs).flatMap fun sg =>
                (cov ch fuel (xs.take a) sg.2.1 sg.2.2).flatMap fun A =>
                  (cov ch fuel (xs.drop a) (t - sg.1) (b - sg.2.2)).map fun B => A ++ B
            else [xs]
          | .groups g =>
            if 2 ≤ g ∧ (xs.length + g - 1) / g < xs.length then
              (cov ch fuel (List.range ((xs.length + g - 1) / g)) t (b / g)).map
                fun β => β.flatMap (grp g xs)
            else [xs] := rfl
    rw [hdef]
    by_cases hb : xs.length ≤ b
    · rw [if_pos hb]
      exact ⟨xs, List.mem_singleton.2 rfl, hS⟩
    rw [if_neg hb]
    by_cases ht : (t == 0) = true
    · rw [if_pos ht]
      have ht0 : t = 0 := beq_iff_eq.1 ht
      have hS0 : S = ∅ := Finset.card_eq_zero.1 (by omega)
      refine ⟨[], List.mem_singleton.2 rfl, ?_⟩
      intro x hx
      rw [hS0] at hx
      exact absurd hx (Finset.notMem_empty x)
    rw [if_neg ht]
    cases hc : ch xs.length t b with
    | whole => exact ⟨xs, List.mem_singleton.2 rfl, hS⟩
    | split a segs =>
      show ∃ B ∈ (if 0 < a ∧ a < xs.length then
              (mkSegs (min t a) b 0 segs).flatMap fun sg =>
                (cov ch fuel (xs.take a) sg.2.1 sg.2.2).flatMap fun A =>
                  (cov ch fuel (xs.drop a) (t - sg.1) (b - sg.2.2)).map fun B => A ++ B
            else [xs]), ∀ x ∈ S, x ∈ B
      by_cases ha : 0 < a ∧ a < xs.length
      · rw [if_pos ha]
        classical
        set S1 := S.filter (fun x => x ∈ xs.take a) with hS1
        set S2 := S.filter (fun x => x ∉ xs.take a) with hS2
        have hsum : S1.card + S2.card = S.card := Finset.card_filter_add_card_filter_not _
        have hS1a : S1.card ≤ a := by
          have h1 : S1 ⊆ (xs.take a).toFinset := by
            intro x hx
            exact List.mem_toFinset.2 (Finset.mem_filter.1 hx).2
          have h2 := Finset.card_le_card h1
          have h3 := List.toFinset_card_le (xs.take a)
          rw [List.length_take] at h3
          omega
        obtain ⟨sg, hsg, hlo, hhi⟩ := mkSegs_cover (min t a) b segs 0 S1.card (Nat.zero_le _)
          (Nat.le_min.2 ⟨by omega, hS1a⟩)
        obtain ⟨A, hA, hAS⟩ := ih (xs.take a) sg.2.1 sg.2.2 S1
          (fun x hx => (Finset.mem_filter.1 hx).2) hhi
        obtain ⟨B, hB, hBS⟩ := ih (xs.drop a) (t - sg.1) (b - sg.2.2) S2
          (by
            intro x hx
            obtain ⟨hxS, hxa⟩ := Finset.mem_filter.1 hx
            have hx' := hS x hxS
            rw [← List.take_append_drop a xs] at hx'
            rcases List.mem_append.1 hx' with h | h
            · exact absurd h hxa
            · exact h)
          (by omega)
        refine ⟨A ++ B, ?_, ?_⟩
        · rw [List.mem_flatMap]
          refine ⟨sg, hsg, ?_⟩
          rw [List.mem_flatMap]
          exact ⟨A, hA, List.mem_map.2 ⟨B, hB, rfl⟩⟩
        · intro x hx
          by_cases hxa : x ∈ xs.take a
          · exact List.mem_append_left _ (hAS x (Finset.mem_filter.2 ⟨hx, hxa⟩))
          · exact List.mem_append_right _ (hBS x (Finset.mem_filter.2 ⟨hx, hxa⟩))
      · rw [if_neg ha]
        exact ⟨xs, List.mem_singleton.2 rfl, hS⟩
    | groups g =>
      show ∃ B ∈ (if 2 ≤ g ∧ (xs.length + g - 1) / g < xs.length then
              (cov ch fuel (List.range ((xs.length + g - 1) / g)) t (b / g)).map
                fun β => β.flatMap (grp g xs)
            else [xs]), ∀ x ∈ S, x ∈ B
      by_cases hg : 2 ≤ g ∧ (xs.length + g - 1) / g < xs.length
      · rw [if_pos hg]
        classical
        have hg0 : 0 < g := by omega
        set S' := S.image (fun x => xs.idxOf x / g) with hS'
        obtain ⟨β, hβ, hβS⟩ := ih (List.range ((xs.length + g - 1) / g)) t (b / g) S'
          (by
            intro i hi
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hi
            exact List.mem_range.2 (div_lt_ceil hg0 (List.idxOf_lt_length_of_mem (hS x hx))))
          (Nat.le_trans Finset.card_image_le hcard)
        refine ⟨β.flatMap (grp g xs), List.mem_map.2 ⟨β, hβ, rfl⟩, ?_⟩
        intro x hx
        have hidx := List.idxOf_lt_length_of_mem (hS x hx)
        rw [List.mem_flatMap]
        refine ⟨xs.idxOf x / g, hβS _ (Finset.mem_image_of_mem _ hx), ?_⟩
        have h1 := mem_grp hg0 hidx
        rw [List.getElem_idxOf] at h1
        exact h1
      · rw [if_neg hg]
        exact ⟨xs, List.mem_singleton.2 rfl, hS⟩

end QEDVerify.Check21

namespace QEDVerify.Check21

theorem grp_subset {g : ℕ} {xs : List ℕ} {i x : ℕ} (h : x ∈ grp g xs i) : x ∈ xs :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)

/-- The blocks consist of elements of `xs`. -/
theorem cov_subset (ch : ℕ → ℕ → ℕ → Choice) :
    ∀ (fuel : ℕ) (xs : List ℕ) (t b : ℕ), ∀ B ∈ cov ch fuel xs t b, ∀ x ∈ B, x ∈ xs := by
  intro fuel
  induction fuel with
  | zero =>
    intro xs t b B hB x hx
    rw [show cov ch 0 xs t b = [xs] from rfl, List.mem_singleton] at hB
    rw [hB] at hx; exact hx
  | succ fuel ih =>
    intro xs t b B hB x hx
    have hdef : cov ch (fuel + 1) xs t b =
        if xs.length ≤ b then [xs]
        else if t == 0 then [[]]
        else
          match ch xs.length t b with
          | .whole => [xs]
          | .split a segs =>
            if 0 < a ∧ a < xs.length then
              (mkSegs (min t a) b 0 segs).flatMap fun sg =>
                (cov ch fuel (xs.take a) sg.2.1 sg.2.2).flatMap fun A =>
                  (cov ch fuel (xs.drop a) (t - sg.1) (b - sg.2.2)).map fun B => A ++ B
            else [xs]
          | .groups g =>
            if 2 ≤ g ∧ (xs.length + g - 1) / g < xs.length then
              (cov ch fuel (List.range ((xs.length + g - 1) / g)) t (b / g)).map
                fun β => β.flatMap (grp g xs)
            else [xs] := rfl
    rw [hdef] at hB
    split_ifs at hB with h1 h2
    · rw [List.mem_singleton] at hB; rw [hB] at hx; exact hx
    · rw [List.mem_singleton] at hB; rw [hB] at hx; exact absurd hx List.not_mem_nil
    · revert hB
      cases ch xs.length t b with
      | whole => intro hB; rw [List.mem_singleton] at hB; rw [hB] at hx; exact hx
      | split a segs =>
        intro hB
        simp only [] at hB
        split_ifs at hB with ha
        · rw [List.mem_flatMap] at hB
          obtain ⟨sg, -, hB⟩ := hB
          rw [List.mem_flatMap] at hB
          obtain ⟨A, hA, hB⟩ := hB
          obtain ⟨B', hB', rfl⟩ := List.mem_map.1 hB
          rcases List.mem_append.1 hx with hx | hx
          · exact List.mem_of_mem_take (ih _ _ _ A hA x hx)
          · exact List.mem_of_mem_drop (ih _ _ _ B' hB' x hx)
        · rw [List.mem_singleton] at hB; rw [hB] at hx; exact hx
      | groups g =>
        intro hB
        simp only [] at hB
        split_ifs at hB with hg
        · obtain ⟨β, -, rfl⟩ := List.mem_map.1 hB
          obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hx
          exact grp_subset hi
        · rw [List.mem_singleton] at hB; rw [hB] at hx; exact hx

end QEDVerify.Check21
