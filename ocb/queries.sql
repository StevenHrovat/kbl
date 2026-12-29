-- OCB-QL: the query language is SQL over the table ocb (see README.md and OCB-QUERY-LANGUAGE.md).
-- Run from the repository root: python3 -m ocb queries [--db PATH]
-- sign, magnitude, status and proof_type are DERIVED, not read from the dumps.
-- magnitude = RAW reader agreement, one final verdict per distinct reader (t2694u, t2696u).
-- Gate: strict 6*agree > 5*total -> settled; otherwise investigate; no counts -> unknown (t2695u, t2697u).

-- Q1 retrieval: passed links whose paper-stated relation WORD is 'treats' (query by relation word; verb_synset is not signed off)
SELECT COUNT(*) AS q1_treats_passed FROM ocb WHERE verdict = 'passed' AND relation = 'treats';

-- Q1b relation classes: paper relation words are verbs; ask words (ask_relation) are their own class, not verbs
SELECT 'verb' AS relation_class, relation AS word, COUNT(*) AS n FROM ocb WHERE relation IS NOT NULL GROUP BY relation
UNION ALL
SELECT 'ask', ask_relation, COUNT(*) FROM ocb WHERE ask_relation IS NOT NULL GROUP BY ask_relation
ORDER BY 1, 3 DESC, 2;

-- Q2 retrieval: links ending at ORPHA:399 (Huntington's disease)
SELECT COUNT(*) AS q2_b_orpha399 FROM ocb WHERE b_id = 'ORPHA:399';
SELECT COALESCE(stated, 'NULL') AS stated, COUNT(*) AS n FROM ocb WHERE b_id = 'ORPHA:399' GROUP BY stated;

-- Q3 retrieval: links touching TSC2 (HGNC:12363) at either end
SELECT COUNT(*) AS q3_touches_tsc2 FROM ocb WHERE a_id = 'HGNC:12363' OR b_id = 'HGNC:12363';
SELECT id, a_id, a_label, relation, b_id, b_label, stated, sign FROM ocb
 WHERE a_id = 'HGNC:12363' OR b_id = 'HGNC:12363' ORDER BY id;

-- Q4 retrieval: not_stated links with no quote (IM-only candidates)
SELECT COUNT(*) AS q4_not_stated_no_quote FROM ocb WHERE stated = 'not_stated' AND quote IS NULL;
SELECT proof_type, COUNT(*) AS n FROM ocb WHERE stated = 'not_stated' GROUP BY proof_type;

-- signs: coverage counts every row; sign math leaves out the rows with no stated value (kept, flagged)
SELECT 'coverage (all rows)' AS scope, sign, COUNT(*) AS n FROM ocb GROUP BY sign
UNION ALL
SELECT 'sign math (no_stated_value = 0)', sign, COUNT(*) FROM ocb WHERE no_stated_value = 0 GROUP BY sign
ORDER BY 1, 2;
SELECT id, task_id, kind, stated, sign, no_stated_value FROM ocb WHERE no_stated_value = 1 ORDER BY id;

-- Q5 first-round agreement (history) with the strict gate result
SELECT id, task_id, a_label, relation, b_label, sign, readers_agree, readers_total, reader_unit, reader_flag,
       magnitude AS first_round_agreement, clears_barrier, status, current_agreement
  FROM ocb WHERE magnitude IS NOT NULL ORDER BY magnitude DESC, id;

-- Q5b magnitude distribution
SELECT CASE WHEN magnitude IS NULL THEN 'NULL (unknown)' ELSE printf('%.4f', magnitude) END AS magnitude,
       COUNT(*) AS n
  FROM ocb GROUP BY magnitude ORDER BY magnitude IS NULL, magnitude DESC;

-- Q5c two-tier status breakdown: settled = 6*agree > 5*total; investigate = counts known and not above 5/6;
-- unknown = no reader counts (needs data).
WITH statuses(position, status, meaning) AS (
  VALUES (1, 'settled', 'strictly above 5/6 raw reader agreement: settled simple statement of facts'),
         (2, 'investigate', 'not strictly above 5/6: flagged; in-house agents scope the whole paper and post new PIQ tasks'),
         (3, 'unknown', 'unknown - needs data')
)
SELECT s.status, s.meaning, COUNT(o.id) AS n
  FROM statuses AS s LEFT JOIN ocb AS o ON o.status = s.status
 GROUP BY s.position, s.status, s.meaning ORDER BY s.position;

-- Q5d why magnitude is unknown
SELECT CASE WHEN magnitude_source IS NULL THEN 'no saved timeline' ELSE 'timeline saved, no verdict events' END AS reason,
       COUNT(*) AS n
  FROM ocb WHERE magnitude IS NULL GROUP BY reason;

-- Q8 investigate flags: first-round agreement kept as history, current agreement reset.
-- The gate only flags; scoping (whole paper, holistic) is done by the in-house agents, who post
-- a new investigation task and generate new PIQs (tables investigations, investigation_piqs).
SELECT o.id, o.task_id, o.paper_id, o.a_label, o.relation, o.b_label, o.sign, o.verdict, o.status,
       o.readers_agree || '/' || o.readers_total AS first_round_agree_of_readers,
       o.magnitude AS first_round_agreement, o.current_agreement,
       (SELECT COUNT(*) FROM ocb AS p WHERE p.paper_id = o.paper_id) AS rows_on_same_paper,
       o.magnitude_note
  FROM ocb AS o WHERE o.status = 'investigate' ORDER BY o.magnitude DESC, o.id;

-- Q8b investigations and their new PIQs (empty until the in-house agents scope one)
SELECT i.id, i.paper_id, i.flagged_rows, i.investigation_task, p.piq_task_id, p.close_action,
       CASE WHEN p.gg_proof IS NULL THEN 'none' ELSE 'present' END AS gg_proof
  FROM investigations AS i LEFT JOIN investigation_piqs AS p ON p.investigation_id = i.id
 ORDER BY i.id, p.piq_task_id;

-- Q9 ranking by current_agreement (t2696u). Bands: ranked (current_agreement present),
-- pending re-read (investigate, current_agreement reset to NULL), unknown (needs data).
-- First-round magnitude is shown as history only, not used as rank.
SELECT CASE WHEN current_agreement IS NOT NULL THEN 'ranked'
            WHEN status = 'investigate' THEN 'pending re-read'
            ELSE 'unknown - needs data' END AS band,
       id, task_id, status, current_agreement, magnitude AS first_round_history
  FROM ocb
 WHERE current_agreement IS NOT NULL OR status = 'investigate'
 ORDER BY current_agreement IS NULL, current_agreement DESC, id;
SELECT CASE WHEN current_agreement IS NOT NULL THEN 'ranked'
            WHEN status = 'investigate' THEN 'pending re-read'
            ELSE 'unknown - needs data' END AS band, COUNT(*) AS n
  FROM ocb GROUP BY band ORDER BY band;

-- Q6 correlation, default 2-hop, directional (stored subject -> object order, from the verb), stated links only.
-- Chains that revisit a node are dropped. Deduplicated by triple (A, B, C).
SELECT COUNT(*) AS q6_two_hop_stated_chains,
       (SELECT COUNT(*) FROM (SELECT DISTINCT h1.a_id, h1.b_id, h2.b_id
          FROM ocb AS h1 JOIN ocb AS h2 ON h1.b_id = h2.a_id
         WHERE h1.stated = 'stated' AND h2.stated = 'stated'
           AND h2.b_id <> h1.a_id AND h1.b_id <> h1.a_id AND h2.b_id <> h2.a_id)) AS q6_distinct_triples
  FROM ocb AS h1 JOIN ocb AS h2 ON h1.b_id = h2.a_id
 WHERE h1.stated = 'stated' AND h2.stated = 'stated'
   AND h2.b_id <> h1.a_id AND h1.b_id <> h1.a_id AND h2.b_id <> h2.a_id;

-- Q6b from a given node: MCM9 (HGNC:21484), distinct triples
SELECT DISTINCT h1.a_id AS a, h1.a_label AS a_label, h1.relation AS hop1, h1.b_id AS b, h1.b_label AS b_label,
       h2.relation AS hop2, h2.b_id AS c, h2.b_label AS c_label
  FROM ocb AS h1 JOIN ocb AS h2 ON h1.b_id = h2.a_id
 WHERE h1.stated = 'stated' AND h2.stated = 'stated'
   AND h2.b_id <> h1.a_id AND h1.b_id <> h1.a_id AND h2.b_id <> h2.a_id
   AND h1.a_id = 'HGNC:21484'
 ORDER BY a, b, c;

-- Q6c synthesis (!) candidates: SETTLED links only (investigate links are provisional; unknown links are not gated).
-- Two-hop chains A -> B -> C of settled stated links whose ends A and C are not joined by any stored
-- stated link in either stored order. Deduplicated by triple. Candidates only; a ! needs a GG proof.
WITH settled AS (
  SELECT * FROM ocb WHERE status = 'settled' AND stated = 'stated'
), candidates AS (
  SELECT DISTINCT h1.a_id AS a, h1.b_id AS b, h2.b_id AS c
    FROM settled AS h1 JOIN settled AS h2 ON h1.b_id = h2.a_id
   WHERE h2.b_id <> h1.a_id AND h1.b_id <> h1.a_id AND h2.b_id <> h2.a_id
     AND NOT EXISTS (SELECT 1 FROM ocb AS d WHERE d.stated = 'stated'
                      AND ((d.a_id = h1.a_id AND d.b_id = h2.b_id) OR (d.a_id = h2.b_id AND d.b_id = h1.a_id)))
)
SELECT (SELECT COUNT(*) FROM settled) AS settled_stated_links,
       (SELECT COUNT(*) FROM candidates) AS synthesis_candidate_triples;

-- Q6d for comparison: the same synthesis query over ALL stated links, whatever their status (the earlier PoC view)
WITH candidates AS (
  SELECT DISTINCT h1.a_id AS a, h1.b_id AS b, h2.b_id AS c
    FROM ocb AS h1 JOIN ocb AS h2 ON h1.b_id = h2.a_id
   WHERE h1.stated = 'stated' AND h2.stated = 'stated'
     AND h2.b_id <> h1.a_id AND h1.b_id <> h1.a_id AND h2.b_id <> h2.a_id
     AND NOT EXISTS (SELECT 1 FROM ocb AS d WHERE d.stated = 'stated'
                      AND ((d.a_id = h1.a_id AND d.b_id = h2.b_id) OR (d.a_id = h2.b_id AND d.b_id = h1.a_id)))
)
SELECT COUNT(*) AS all_status_candidate_triples FROM candidates;

-- Q6e symmetric reading, as a VIEW only (default is directional from the verb):
-- unordered pairs of stated links that share any middle term, whichever stored end it sits at.
WITH ends AS (
  SELECT id, a_id AS mid, b_id AS other FROM ocb WHERE stated = 'stated' AND a_id IS NOT NULL AND b_id IS NOT NULL
  UNION ALL
  SELECT id, b_id AS mid, a_id AS other FROM ocb WHERE stated = 'stated' AND a_id IS NOT NULL AND b_id IS NOT NULL
)
SELECT COUNT(*) / 2 AS q6e_symmetric_view_pairs_sharing_a_middle_term
  FROM ends AS x JOIN ends AS y ON x.mid = y.mid AND x.id < y.id
 WHERE x.other <> y.other;

-- Q6f stated chains in which an investigate item is one hop: provisional, starting points for scoping only.
SELECT DISTINCT h1.a_id AS a, h1.b_id AS b, h2.b_id AS c,
       h1.task_id AS task1, h1.status AS status1, h2.task_id AS task2, h2.status AS status2
  FROM ocb AS h1 JOIN ocb AS h2 ON h1.b_id = h2.a_id
 WHERE h1.stated = 'stated' AND h2.stated = 'stated'
   AND h2.b_id <> h1.a_id AND h1.b_id <> h1.a_id AND h2.b_id <> h2.a_id
   AND (h1.status = 'investigate' OR h2.status = 'investigate')
 ORDER BY a, b, c, task1, task2;

-- Q7 per-Ek ordinals: rd declares reader-agreement magnitude only; others are candidates.
SELECT ek, ordinal, column_name, direction, position, status, declared_by FROM ek_ordinals
 ORDER BY ek, position IS NULL, position, ordinal;
