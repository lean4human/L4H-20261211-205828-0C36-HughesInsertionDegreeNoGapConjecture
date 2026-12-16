import Target

private def alternatingWord : List Bool := [true, false, true, false, true]

private def sourceLanguage : Set (List Bool) :=
  {w | w = [] ∨ w = [true, true, true]}

private def baseLanguage : Set (List Bool) :=
  {w | w ≠ alternatingWord}

private abbrev Insertion (k : Nat) (w : List Bool) : Prop :=
  ∃ (pieces : List (List Bool × List Bool)) (tail : List Bool),
    pieces.length = k ∧
      (pieces.map Prod.snd).flatten ∈ sourceLanguage ∧
      ((pieces.map Prod.fst).flatten ++ tail) ∈ baseLanguage ∧
      (pieces.map (fun piece => piece.1 ++ piece.2)).flatten ++ tail = w

private theorem sourcePiece_length_le_one (piece : List Bool)
    (hSource : piece <:+: [true, true, true]) (hWord : piece <:+: alternatingWord) :
    piece.length ≤ 1 := by
  rcases piece with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · decide
  · simp
  have ha : a = true := by
    simpa using hSource.mem (by simp : a ∈ a :: b :: rest)
  have hb : b = true := by
    simpa using hSource.mem (by simp : b ∈ a :: b :: rest)
  subst a
  subst b
  have hAdjacent : [true, true] <:+: alternatingWord :=
    (List.prefix_append [true, true] rest).isInfix.trans hWord
  exact ((by decide : ¬ [true, true] <:+: alternatingWord) hAdjacent).elim

private theorem sourceLength_le_pieceCount (pieces : List (List Bool × List Bool))
    (h : ∀ p ∈ pieces, p.2.length ≤ 1) :
    (pieces.map Prod.snd).flatten.length ≤ pieces.length := by
  induction pieces with
  | nil => simp
  | cons p pieces ih =>
      have hp := h p (List.mem_cons_self ..)
      have hrest := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
      omega

private theorem alternatingWord_requires_three {k : Nat}
    (h : Insertion k alternatingWord) : 3 ≤ k := by
  rcases h with ⟨pieces, tail, hCount, hSource, hBase, hWord⟩
  change _ = [] ∨ _ = [true, true, true] at hSource
  rcases hSource with hEmpty | hTriple
  · have hMaps : pieces.map (fun p => p.1 ++ p.2) = pieces.map Prod.fst := by
      apply List.map_congr_left
      intro p hp
      have hSnd := List.flatten_eq_nil_iff.mp hEmpty p.2 (List.mem_map_of_mem hp)
      simp [hSnd]
    rw [hMaps] at hWord
    exact (hBase hWord).elim
  · have hBound := sourceLength_le_pieceCount pieces (fun p hp => by
      apply sourcePiece_length_le_one
      · rw [← hTriple]
        exact List.infix_of_mem_flatten (List.mem_map_of_mem hp)
      · rw [← hWord]
        have hPiece : p.1 ++ p.2 <:+:
            (pieces.map (fun q => q.1 ++ q.2)).flatten :=
          List.infix_of_mem_flatten (List.mem_map.mpr ⟨p, hp, rfl⟩)
        exact (List.suffix_append p.1 p.2).isInfix.trans
          (hPiece.trans (List.prefix_append _ tail).isInfix))
    simpa [hTriple, hCount] using hBound

/-- Formalizes the binary counterexample recorded in the frozen topic manuscript.
The alternating word has minimum degree three, while all other words have degree one. -/
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hThree : Insertion 3 alternatingWord :=
    ⟨[([], [true]), ([false], [true]), ([false], [true])], [], rfl,
      Or.inr rfl, by
        change [false, false] ≠ alternatingWord
        decide, rfl⟩
  have hGap := h Bool sourceLanguage baseLanguage 3
    ⟨by decide, alternatingWord, hThree,
      fun j _ hj hInsert => (Nat.not_le_of_lt hj) (alternatingWord_requires_three hInsert)⟩
    2 (by decide) (by decide)
  rcases hGap with ⟨_, w, hTwo, hMin⟩
  by_cases hw : w = alternatingWord
  · subst w
    exact (by decide : ¬ 3 ≤ 2) (alternatingWord_requires_three hTwo)
  · have hOne : Insertion 1 w := ⟨[(w, [])], [], rfl, Or.inl rfl,
        by simpa [baseLanguage] using hw, by simp⟩
    exact hMin 1 (by decide) (by decide) hOne
