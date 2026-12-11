---
name: Polycube Lab
description: A mathematics exhibit for assembling and inspecting polycube tilings.
colors:
  bg: "#11151c"
  panel: "#191e26"
  toolbar: "#1c222c"
  field: "#222935"
  raised: "#313b49"
  line: "#343d4a"
  muted: "#adb8c9"
  ink: "#f4f7fc"
  accent: "#52e1c1"
  accent-hover: "#80efd3"
  on-accent: "#092b26"
  error: "#ff9999"
  teal: "rgb(52, 207, 186)"
  orange: "rgb(255, 145, 80)"
  blue: "rgb(117, 142, 249)"
  violet: "rgb(197, 137, 249)"
  gold: "rgb(255, 201, 83)"
typography:
  display: {fontFamily: "Manrope, sans-serif", fontSize: "1.28rem", fontWeight: 800, letterSpacing: "-.035em"}
  headline: {fontFamily: "Manrope, sans-serif", fontSize: "1.28rem", fontWeight: 750, letterSpacing: "-.025em"}
  body: {fontFamily: "Manrope, sans-serif", fontSize: ".9375rem", fontWeight: 500, lineHeight: 1.6}
  label: {fontFamily: "Manrope, sans-serif", fontSize: ".875rem", fontWeight: 650, lineHeight: 1.2}
  action: {fontFamily: "Manrope, sans-serif", fontSize: ".9375rem", fontWeight: 800, lineHeight: 1.2}
  data: {fontFamily: "ui-monospace, monospace", fontSize: ".875rem", lineHeight: 1.5}
rounded: {button: "7px", control: "10px", editor: "12px", playback: "15px", dialog: "16px"}
spacing: {tools: "4px", controls: "12px", panel: "clamp(20px, 2vw, 34px)", mobile: "16px"}
components:
  primary: {backgroundColor: "{colors.accent}", textColor: "{colors.on-accent}", typography: "{typography.action}", rounded: "{rounded.control}", height: "46px", padding: "0 20px"}
  primary-hover: {backgroundColor: "{colors.accent-hover}"}
  segment: {textColor: "{colors.muted}", typography: "{typography.label}", rounded: "{rounded.button}", height: "34px"}
  segment-active: {backgroundColor: "{colors.raised}", textColor: "{colors.ink}"}
  coordinates: {backgroundColor: "{colors.field}", textColor: "{colors.ink}", typography: "{typography.data}", rounded: "{rounded.control}", padding: "{spacing.controls}"}
  navigation: {typography: "{typography.label}", height: "38px"}
  play: {backgroundColor: "{colors.accent}", textColor: "{colors.bg}", rounded: "50%", size: "38px"}
  playback: {backgroundColor: "{colors.toolbar}", rounded: "{rounded.playback}", padding: "14px 20px 14px 16px"}
---

# Polycube Lab

## Overview

**Creative North Star** "Mathematics exhibit"

The editor shows the piece on a fading grid. The stage shows how copies fit against a dark field of dots. Controls sit along the edges so visitors can follow a piece through the assembly.

**Key characteristics**

- Bright solids with fine seams
- Compact labels and thin panel borders

## Colors

Turquoise marks primary actions, keyboard focus and successful results. Pink signals removal, errors and obstructions. Slate separates tools from the stage. White labels carry the result above muted explanatory text.

**Tile color.** Keep each copy the same hue across its faces. Dim the surrounding copies when a visitor selects a tile.

## Typography

Manrope uses tight spacing for headings and tabular figures for changing values. Set coordinates, period vectors and placement data in monospace.

## Layout

The editor occupies a left column (`clamp(328px, 26.4vw, 404px)`). The stage fills the remaining width. At 1100px and below, the axes and zoom tools move above playback. At 760px and below, stack the stage above the editor and place Run solver beside the editor heading.

## Elevation & Depth

Use flat, bordered controls. Orthographic projection preserves scale as pieces turn. A soft elliptical shadow sits under the assembly. Shade faces by orientation and draw bevels only at cube sizes of 24px or more.

## Shapes

Round the control groups more than their inner buttons. Use circles for play and slider handles. Keep cube edges straight.

## Components

Pressed segments use a lighter fill and a bright label. Keyboard focus draws a turquoise outline (2px). The Tiles slider reveals placements in order. Explode moves each copy away from the center without changing its shape.

## Do's and Don'ts

- **Do** keep manual assembly controls available with reduced motion.
- **Don't** autoplay assembly or scroll smoothly when visitors prefer reduced motion.
