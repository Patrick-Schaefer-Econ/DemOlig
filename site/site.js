// The site of the paper's appendix: typeset the formulas with KaTeX,
// open the formalisation a link points into, the "claims only" view of an aligned proof, the
// formula behind a reference to an equation, and the marks of the graph of a proof's steps.
(function () {
  "use strict";

  function typeset() {
    var errors = 0;
    if (typeof katex === "undefined") {
      document.documentElement.setAttribute("data-katex-errors", "-1");
      return;
    }
    document.querySelectorAll(".math").forEach(function (el) {
      var tex = el.textContent;
      try {
        katex.render(tex, el, {
          displayMode: el.classList.contains("display"),
          throwOnError: true,
          strict: "ignore",
          trust: false
        });
      } catch (e) {
        errors += 1;
        el.classList.add("math-error");
        el.title = String(e.message || e);
        el.textContent = tex;
      }
    });
    document.documentElement.setAttribute("data-katex-errors", String(errors));
  }

  // A link to #label opens the <details> around its target, so that a step or a
  // declaration reached from elsewhere is visible.
  function reveal() {
    if (sourceLines()) return;
    var id = decodeURIComponent(location.hash.slice(1));
    if (!id) return;
    var el = document.getElementById(id);
    if (!el) return;
    for (var p = el; p; p = p.parentElement) {
      if (p.tagName === "DETAILS") p.open = true;
    }
    if (el.tagName === "DETAILS") el.open = true;
    el.scrollIntoView();
  }

  // On a page of the Lean sources, #La-Lb highlights the lines a to b (a declaration the
  // site links to) and #La the line a; the view starts a few lines above.
  function sourceLines() {
    document.querySelectorAll(".row.hl").forEach(function (el) { el.classList.remove("hl"); });
    var m = /^#L(\d+)(?:-L(\d+))?$/.exec(location.hash);
    if (!m) return false;
    var a = +m[1], b = m[2] ? +m[2] : a, first = null;
    for (var k = a; k <= b; k++) {
      var el = document.getElementById("L" + k);
      if (!el) break;
      el.classList.add("hl");
      if (!first) first = el;
    }
    if (!first) return false;
    (document.getElementById("L" + Math.max(1, a - 3)) || first).scrollIntoView();
    return true;
  }

  function proofTools() {
    document.querySelectorAll(".aligned-proof").forEach(function (proof) {
      if (!proof.querySelector(".step")) return;  // the idea and an argument, no steps
      var bar = document.createElement("div");
      bar.className = "proof-tools";
      var b = document.createElement("button");
      b.type = "button";
      b.textContent = "Claims only";
      b.setAttribute("aria-pressed", "false");
      b.addEventListener("click", function () {
        var on = proof.classList.toggle("claims-only");
        b.setAttribute("aria-pressed", on ? "true" : "false");
      });
      bar.appendChild(b);
      var idea = proof.querySelector(".idea");
      if (idea) idea.after(bar); else proof.prepend(bar);
    });
  }

  // A tip shown below the element it explains (above it where there is no room below),
  // inside the window.
  function place(tip, el) {
    tip.hidden = false;
    var r = el.getBoundingClientRect();
    var w = tip.offsetWidth;
    var left = Math.max(8, Math.min(r.left + window.scrollX,
                                    window.scrollX + document.documentElement.clientWidth - w - 8));
    var top = r.bottom + window.scrollY + 6;
    if (r.bottom + tip.offsetHeight + 12 > window.innerHeight && r.top > tip.offsetHeight + 12) {
      top = r.top + window.scrollY - tip.offsetHeight - 6;
    }
    tip.style.left = left + "px";
    tip.style.top = top + "px";
  }

  // The formula of an equation a reference points to (eq-previews.js): on hover, or on a tap
  // on a touch screen, where a first tap on a link shows the formula and the tip links to it.
  function eqPreviews() {
    var eqs = window.EQ_PREVIEWS;
    if (!eqs || typeof katex === "undefined") return;
    var tip = document.createElement("div");
    tip.className = "eq-tip";
    tip.setAttribute("role", "tooltip");
    tip.hidden = true;
    document.body.appendChild(tip);
    var current = null, touch = false;

    function fill(e) {
      tip.textContent = "";
      var head = document.createElement("div");
      head.className = "eq-tip-head";
      head.textContent = "(" + e[0] + ")" + (e[1] ? " · " + e[1] : " · main text");
      tip.appendChild(head);
      var m = document.createElement("div");
      m.className = "eq-tip-math";
      try {
        katex.render(e[2], m, { displayMode: true, throwOnError: false, strict: "ignore", trust: false });
      } catch (err) {
        m.textContent = e[2];
      }
      tip.appendChild(m);
      if (e[3]) {
        var a = document.createElement("a");
        a.href = e[3];
        a.className = "eq-tip-go";
        a.textContent = "Go to (" + e[0] + ")";
        tip.appendChild(a);
      }
    }
    function show(el) {
      var e = eqs[el.getAttribute("data-eq")];
      if (!e) return;
      current = el;
      fill(e);
      place(tip, el);
    }
    function hide() { tip.hidden = true; current = null; }
    document.addEventListener("pointerdown", function (e) {
      touch = e.pointerType === "touch" || e.pointerType === "pen";
    }, true);
    document.addEventListener("mouseover", function (e) {
      if (touch) return;  // the mouse events a tap emulates
      var el = e.target.closest && e.target.closest("[data-eq]");
      if (el) { if (el !== current) show(el); } else if (current && !tip.contains(e.target)) hide();
    });
    document.addEventListener("click", function (e) {
      var el = e.target.closest && e.target.closest("[data-eq]");
      if (el) {
        if (el !== current && (touch || el.tagName !== "A")) { e.preventDefault(); show(el); }
        return;
      }
      if (!tip.contains(e.target)) hide();
      else if (e.target.closest("a")) hide();
    });
    document.addEventListener("keydown", function (e) { if (e.key === "Escape") hide(); });
    window.addEventListener("scroll", function () { if (current) place(tip, current); }, { passive: true });
  }

  // The graph of the steps of a long proof: a step under the pointer marks its arcs.
  function stepGraphs() {
    document.querySelectorAll(".sg").forEach(function (g) {
      function mark(i) {
        g.querySelectorAll(".sg-arcs path[data-a]").forEach(function (p) {
          var on = i !== null && (p.getAttribute("data-a") === i || p.getAttribute("data-b") === i);
          p.classList.toggle("hl", on);
        });
        g.querySelectorAll(".sg-rows li").forEach(function (li) {
          li.classList.toggle("hl", li.getAttribute("data-i") === i);
        });
      }
      g.querySelectorAll(".sg-rows li").forEach(function (li) {
        li.addEventListener("mouseenter", function () { mark(li.getAttribute("data-i")); });
        li.addEventListener("focusin", function () { mark(li.getAttribute("data-i")); });
      });
      g.addEventListener("mouseleave", function () { mark(null); });
    });
  }

  // The meaning of a name in the Lean code: its full name and the first sentence of its
  // docstring (lean-docs.js), shown on hover, or on a tap on a touch screen.
  function leanDocs() {
    var docs = window.LEAN_DOCS;
    if (!docs) return;
    var tip = document.createElement("div");
    tip.className = "lean-tip";
    tip.setAttribute("role", "tooltip");
    tip.hidden = true;
    document.body.appendChild(tip);
    var current = null;

    function fill(row) {
      tip.textContent = "";
      var head = document.createElement("code");
      head.className = "lean-tip-name";
      head.textContent = row[0];
      tip.appendChild(head);
      if (row[2]) {
        var t = document.createElement("code");
        t.className = "lean-tip-type";
        t.textContent = row[2];
        tip.appendChild(t);
      }
      if (!row[1]) return;
      var p = document.createElement("div");
      row[1].split("`").forEach(function (part, k) {
        if (k % 2) {
          var c = document.createElement("code");
          c.textContent = part;
          p.appendChild(c);
        } else {
          p.appendChild(document.createTextNode(part));
        }
      });
      tip.appendChild(p);
    }
    function show(el) {
      var row = docs[+el.getAttribute("data-d")];
      if (!row) return;
      current = el;
      fill(row);
      place(tip, el);
    }
    function hide() { tip.hidden = true; current = null; }
    document.addEventListener("mouseover", function (e) {
      var el = e.target.closest && e.target.closest("[data-d]");
      if (el) show(el); else if (current && !tip.contains(e.target)) hide();
    });
    document.addEventListener("click", function (e) {
      var el = e.target.closest && e.target.closest("[data-d]");
      if (el && el !== current) show(el); else if (!tip.contains(e.target)) hide();
    });
    document.addEventListener("keydown", function (e) { if (e.key === "Escape") hide(); });
    window.addEventListener("scroll", function () { if (current) show(current); }, { passive: true });
  }

  // For the check of gen.py, which opens every page in a frame of a phone's width: how far the
  // page is wider than its window, and the innermost element that sticks out, sent to the
  // checking page. Elements inside a box that scrolls sideways (code, displays) do not count.
  function sticksOut(el, w) {
    var r = el.getBoundingClientRect();
    if (!(r.right > w + 1 && r.width > 0)) return false;
    for (var p = el.parentElement; p && p !== document.body; p = p.parentElement) {
      var o = getComputedStyle(p).overflowX;
      if (o === "auto" || o === "scroll" || o === "hidden") return false;
    }
    return true;
  }
  function measure() {
    var root = document.documentElement, w = root.clientWidth, culprit = "";
    var excess = Math.max(0, root.scrollWidth - w);
    if (excess > 0) {
      var all = document.body.querySelectorAll("*");
      for (var k = 0; k < all.length && !culprit; k++) {
        var el = all[k];
        if (!sticksOut(el, w)) continue;
        var inner = Array.prototype.some.call(el.children, function (c) { return sticksOut(c, w); });
        if (!inner) {
          culprit = el.tagName.toLowerCase() + "." + String(el.getAttribute("class") || "")
            .split(" ").join(".") + " " + (el.textContent || "").trim().slice(0, 60);
        }
      }
    }
    window.parent.postMessage({
      check: "site", page: location.pathname.split("/").pop(), width: w, excess: excess,
      at: culprit, katex: +root.getAttribute("data-katex-errors")
    }, "*");
  }

  function start() {
    if (window.parent !== window) {
      window.addEventListener("load", function () { setTimeout(measure, 50); });
    }
    typeset();
    leanDocs();
    eqPreviews();
    stepGraphs();
    proofTools();
    reveal();
    window.addEventListener("hashchange", reveal);
  }

  if (document.readyState === "loading") document.addEventListener("DOMContentLoaded", start);
  else start();
})();
